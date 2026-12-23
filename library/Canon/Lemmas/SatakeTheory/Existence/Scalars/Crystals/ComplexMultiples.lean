import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.TuplePoints
import Canon.Lemmas.SatakeTheory.IndProper.PointCohomology.StructurePullback

/-!
# Multiples of tuples of complexes on schemes

On schemes over a ring `k` the elements of `k` multiply all complexes of modules, hence the members
of tuples of complexes.  Inverse images of complexes of D-modules, glued by transport, keep such
multiples.

## Main definitions and results

* `SatakeTheory.complexMultiple K c`, `SatakeTheory.tupleMultiple A c`: the multiples.
* `SatakeTheory.comp_tupleMultiple`: they commute with maps of tuples that are unary at each place.
* `SatakeTheory.crystalTuples_map_eq`: inverse images of multiples.
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry DerivedGeometry.SmoothCrystals
open AlgebraicGeometry.Scheme (GradedSection KFlatTuple)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- Multiplication of a complex of modules on a scheme over `k` by an element of `k`. -/
def complexMultiple {X : Over (Spec (CommRingCat.of k))} (K : CochainComplex X.left.Modules ℤ)
    (c : k) : K ⟶ K where
  f n := Scheme.Modules.scale (K.X n) (algebraMap k Γ(X.left, ⊤) c)
  comm' _ _ _ := Scheme.Modules.scale_naturality _ _

/-- Its values. -/
theorem complexMultiple_app {X : Over (Spec (CommRingCat.of k))}
    (K : CochainComplex X.left.Modules ℤ) (c : k) (n : ℤ) {U : X.left.Opens} (s : Γ(K.X n, U)) :
    ((complexMultiple K c).f n).app U s = algebraMap k Γ(X.left, U) c • s := by
  refine (Scheme.Modules.scale_app _ _ s).trans (congrArg (fun r : Γ(X.left, U) => r • s) ?_)
  exact (restrictSections X (le_top : U ≤ ⊤)).commutes c

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Multiplication of the members of a tuple of complexes by an element of `k`. -/
def tupleMultiple (A : KFlatTuple P) (c : k) : A ⟶ A :=
  KFlatTuple.ofHoms (X := A.base) (K := A.complex) (L := A.complex) fun i =>
    ObjectProperty.homMk (complexMultiple (A.complex i).obj c)

/-- **Multiples commute with maps of tuples that are unary at each place.** -/
theorem comp_tupleMultiple {A B : KFlatTuple P} (F : A ⟶ B)
    (h : ∀ j, ∃ i, F.index i = some j ∧ ∀ i', F.index i' = some j → i' = i) (c : k) :
    F ≫ tupleMultiple B c = tupleMultiple A c ≫ F := by
  refine KFlatTuple.comp_ofHoms_eq_ofHoms_comp _ F.base F.index F.map F.map _ fun j U x q => ?_
  obtain ⟨i, hi, hu⟩ := h j
  let i₀ : {i : Fin A.arity // F.index i = some j} := ⟨i, hi⟩
  let x' := fun p : {i : Fin A.arity // F.index i = some j} => x p.1
  let v := (x' i₀).2
  have hx : x' = Function.update x' i₀ ⟨(x' i₀).1, v⟩ := (Function.update_eq_self i₀ x').symm
  have hxc : (fun p : {i : Fin A.arity // F.index i = some j} =>
      (x p.1).mapHom (complexMultiple (A.complex p.1).obj c)) =
        Function.update x' i₀ ⟨(x' i₀).1, algebraMap k Γ(A.base.obj.left, U) c • v⟩ := by
    funext p
    obtain rfl : p = i₀ := Subtype.ext (hu p.1 p.2)
    rw [Function.update_self]
    exact Sigma.ext rfl (heq_of_eq (complexMultiple_app _ c _ _))
  refine (complexMultiple_app _ c q _).trans (Eq.trans ?_
    (congrArg (fun y => (F.map j).app U y q) hxc).symm)
  refine Eq.trans ?_ ((F.map j).map_smul U x' i₀ _ _ v q).symm
  exact congrArg₂ (fun a b => a • b) (PointCohomology.app_algebraMap F.base U c).symm
    (congrArg (fun y => (F.map j).app U y q) hx)

/-- Endomorphisms that multiply all sections by an element of `k` are multiples. -/
theorem ofHoms_eq_tupleMultiple {A : KFlatTuple P} {c : k} {χ : ∀ i, A.complex i ⟶ A.complex i}
    (h : ∀ i n (U : A.base.obj.left.Opens) (s : Γ((A.complex i).obj.X n, U)),
      ((χ i).hom.f n).app U s = algebraMap k Γ(A.base.obj.left, U) c • s) :
    KFlatTuple.ofHoms (X := A.base) χ = tupleMultiple A c :=
  congrArg (KFlatTuple.ofHoms (X := A.base)) (funext fun i => ObjectProperty.hom_ext _
    (HomologicalComplex.hom_ext _ _ fun n => Scheme.Modules.hom_ext _ _ fun U =>
      ConcreteCategory.hom_ext _ _ fun s => (h i n U s).trans (complexMultiple_app _ c n s).symm))

section Crystals

open DModuleTuple CrystalPoint

/-- Multiples for any functor to complexes of quasi-coherent sheaves. -/
theorem ofHoms_single_eq_tupleMultiple
    (F : ∀ Z : P.FullSubcategory, (isKFlatDModuleComplex Z.obj).FullSubcategory ⥤
      (Scheme.isKFlatQuasicoherent Z.obj.left).FullSubcategory)
    {X : P.FullSubcategory} {K : (isKFlatDModuleComplex X.obj).FullSubcategory} {c : k}
    (χ : (F X).obj K ⟶ (F X).obj K)
    (h : ∀ (n : ℤ) (U : X.obj.left.Opens) (s : Γ(((F X).obj K).obj.X n, U)),
      (χ.hom.f n).app U s = algebraMap k Γ(X.obj.left, U) c • s) :
    KFlatTuple.ofHoms (X := (singleObj X K).base)
        (K := fun i => (F (singleObj X K).base).obj ((singleObj X K).complex i))
        (L := fun i => (F (singleObj X K).base).obj ((singleObj X K).complex i)) (fun _ => χ) =
      tupleMultiple (⟨(singleObj X K).base, (singleObj X K).arity, fun i =>
        (F (singleObj X K).base).obj ((singleObj X K).complex i)⟩ : KFlatTuple P) c :=
  ofHoms_eq_tupleMultiple (A := ⟨(singleObj X K).base, (singleObj X K).arity, fun i =>
    (F (singleObj X K).base).obj ((singleObj X K).complex i)⟩) fun _ => h

/-- **A constant times the identity of a complex of D-modules** is its multiple. -/
theorem scalarMap_eq_tupleMultiple (X : P.FullSubcategory)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (c : k) :
    (PointCohomology.scalarMap X K c).1 = tupleMultiple (singleObj X K).toKFlatTuple c :=
  ofHoms_single_eq_tupleMultiple (fun Z => underlyingKFlat Z.obj)
    ((underlyingKFlat X.obj).map (ObjectProperty.homMk (c • 𝟙 K.obj)))
    (PointCohomology.forgetActionComplex_scalar_app K.obj c)

variable {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {z : CrystalPoint P Q} {F : z ⟶ z} {c : k}

/-- The map of inverse images of a multiple. -/
theorem crystalMap_eq_tupleMultiple (hs : F.source = 𝟙 _)
    (hF : F.tuple.1 = tupleMultiple z.tuple.toKFlatTuple c) :
    crystalMap F = tupleMultiple (crystalTop z) c := by
  have h : underlyingHom F.tuple ≫ toPoint z = toPoint z ≫ tupleMultiple (crystalTop z) c := by
    refine Eq.trans (congrArg (fun Φ : z.tuple.toKFlatTuple ⟶ z.tuple.toKFlatTuple =>
      (⟨Φ.base, Φ.index, Φ.map⟩ : underlyingTuple z.tuple ⟶ underlyingTuple z.tuple) ≫ toPoint z)
        hF) ?_
    exact (comp_tupleMultiple (toPoint z) (fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩)
      c).symm
  refine hom_ext ((crystalMap_base F).trans hs) ((toPoint_crystalMap F).trans ?_)
  refine (transportHom_self _ ?_ F.close).trans h
  rw [h, hs]
  rfl

/-- **Inverse images of multiples.** -/
theorem crystalTuples_map_eq [Algebra ℚ k] (hs : F.source = 𝟙 _)
    (hF : F.tuple.1 = tupleMultiple z.tuple.toKFlatTuple c) :
    (crystalTuples P Q).map F = tupleMultiple ((crystalTuples P Q).obj z) c :=
  congrArg (fun Φ : crystalTop z ⟶ crystalTop z =>
    (⟨Φ.base, Φ.index, Φ.map⟩ : (crystalTuples P Q).obj z ⟶ (crystalTuples P Q).obj z))
      (crystalMap_eq_tupleMultiple hs hF)

end Crystals

end SatakeTheory
