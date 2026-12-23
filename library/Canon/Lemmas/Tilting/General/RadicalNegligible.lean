/-
The radical of the endomorphism ring of an indecomposable module is negligible.
-/
import Canon.Tilting.Category
import Canon.Lemmas.Hopf.FDRepLocal
import Canon.Lemmas.Hopf.FDRepNilpotentTrace
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.Tilting.PivotalElement

/-!
# Negligible morphisms of indecomposable modules

Let `P` be a class of finite-dimensional representations of the restricted quantum group of a
Cartan datum of finite type that is closed under tensor products and duals, such as the class
of tilting modules, and assume that the pivotal structure of `K_{2ρ}` on it is spherical.  The
traces of this category are quantum traces of linear maps, and the quantum trace of a nilpotent
endomorphism is zero.  For indecomposable members of `P`, whose endomorphisms are nilpotent or
invertible, this determines the negligible morphisms:

* every morphism between two indecomposable members that are not isomorphic is negligible;
* the nilpotent endomorphisms of an indecomposable member, the radical of its endomorphism
  ring, are negligible;
* over an algebraically closed field, the identity of an indecomposable member is negligible
  exactly when its dimension is zero, and otherwise the endomorphisms of its image in the
  quotient by the negligible morphisms are the scalars.

So the images of the indecomposable members of nonzero dimension are simple objects of the
quotient, in the sense of Barrett and Westbury, and two of them are isomorphic only if the
members are.  This replaces, in the semisimplification of the tilting modules, the
identification of the surviving modules with simple Weyl modules.

## Main results

* `QuantumGroup.RestrictedUq.leftTrace_eq_zero_of_isNilpotent`
* `QuantumGroup.RestrictedUq.mem_negligible_of_not_nonempty_iso`
* `QuantumGroup.RestrictedUq.mem_negligible_of_isNilpotent`
* `QuantumGroup.RestrictedUq.id_mem_negligible_iff_dim_eq_zero`
* `QuantumGroup.RestrictedUq.isSimpleObject_quotientFunctor_obj`
* `QuantumGroup.RestrictedUq.nonempty_iso_of_nonempty_iso_quotientFunctor_obj`
* the same for indecomposable tilting modules, in the namespace `Tilting`.
-/

universe u

namespace QuantumGroup

namespace RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

/-- The left trace of a nilpotent endomorphism vanishes, in a category of finite-dimensional
representations of the restricted quantum group with the pivotal structure of `K_{2ρ}`. -/
theorem leftTrace_eq_zero_of_isNilpotent {T : P.FullSubcategory} {f : T ⟶ T}
    (hf : IsNilpotent f.hom.1) : PivotalCategoryB.leftTrace f = 0 := by
  ext : 1
  exact Hopf.FDRep.leftTrace_eq_zero_of_isNilpotent (isPivotalElem_K_twoRho C ζ Fact.out) hf

variable [IsSpherical P.FullSubcategory]

/-- A morphism all of whose composites with morphisms in the opposite direction are nilpotent
is negligible. -/
theorem mem_negligible_of_forall_isNilpotent_comp {T T' : P.FullSubcategory} (f : T ⟶ T')
    (h : ∀ g : T' ⟶ T, IsNilpotent (f ≫ g).hom.1) :
    f ∈ (TensorIdeal.negligible k P.FullSubcategory).hom T T' :=
  (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f).2 fun g =>
    leftTrace_eq_zero_of_isNilpotent C ζ P (h g)

/-- Every morphism between two indecomposable representations that are not isomorphic is
negligible: its composites with the morphisms in the opposite direction are nilpotent. -/
theorem mem_negligible_of_not_nonempty_iso {T T' : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (hT' : ∀ e : T'.obj ⟶ T'.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T'.obj)
    (h : ¬ Nonempty (T.obj ≅ T'.obj)) (f : T ⟶ T') :
    f ∈ (TensorIdeal.negligible k P.FullSubcategory).hom T T' :=
  mem_negligible_of_forall_isNilpotent_comp C ζ P f fun g =>
    Hopf.FDRep.isNilpotent_comp_of_not_nonempty_iso hT hT' h f.hom g.hom

/-- A nilpotent endomorphism of an indecomposable representation is negligible: the radical of
the endomorphism ring is negligible. -/
theorem mem_negligible_of_isNilpotent {T : P.FullSubcategory} (hnt : Nontrivial T.obj.V)
    (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) {f : T ⟶ T}
    (hf : IsNilpotent f.hom.1) : f ∈ (TensorIdeal.negligible k P.FullSubcategory).hom T T :=
  mem_negligible_of_forall_isNilpotent_comp C ζ P f fun g =>
    Hopf.FDRep.isNilpotent_comp_of_isNilpotent hT hf g.hom

/-- Over an algebraically closed field every endomorphism of an indecomposable representation
is a scalar multiple of the identity plus a negligible endomorphism. -/
theorem exists_sub_smul_mem_negligible [IsAlgClosed k] {T : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (f : T ⟶ T) :
    ∃ c : k, f - c • 𝟙 T ∈ (TensorIdeal.negligible k P.FullSubcategory).hom T T := by
  obtain ⟨c, hc⟩ := Hopf.FDRep.exists_isNilpotent_sub_smul_of_indecomposable hT f.hom
  exact ⟨c, mem_negligible_of_isNilpotent C ζ P hnt hT (f := f - c • 𝟙 T) hc⟩

/-- Over an algebraically closed field the identity of an indecomposable representation is
negligible exactly when the dimension of the representation is zero. -/
theorem id_mem_negligible_iff_dim_eq_zero [IsAlgClosed k] {T : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k P.FullSubcategory).hom T T ↔ PivotalCategoryB.dim T = 0 := by
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  constructor
  · intro h
    have h1 := h (𝟙 T)
    rwa [Category.comp_id] at h1
  · intro h g
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_negligible C ζ P hnt hT g
    have h1 := (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero _).1 hc (𝟙 T)
    rw [Category.comp_id] at h1
    have h2 : g = (g - c • 𝟙 T) + c • 𝟙 T := (sub_add_cancel g _).symm
    rw [Category.id_comp, h2, PivotalCategoryB.leftTrace_add, h1,
      PivotalCategoryB.leftTrace_smul, zero_add]
    exact (congrArg (c • ·) h).trans (smul_zero c)

/-- Over an algebraically closed field, the image in the quotient by the negligible morphisms
of an indecomposable representation whose identity is not negligible is a simple object, in
the sense that its endomorphisms are the scalars. -/
theorem isSimpleObject_quotientFunctor_obj [IsAlgClosed k] {T : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (h : 𝟙 T ∉ (TensorIdeal.negligible k P.FullSubcategory).hom T T) :
    IsSimpleObject k ((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T) := by
  have hmap : ∀ a : k,
      algebraMap k (End ((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T)) a =
        (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.map (a • 𝟙 T) := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [hmap, TensorIdeal.quotientFunctor_map_eq_zero_iff] at ha
    by_contra ha0
    apply h
    have h1 := ((TensorIdeal.negligible k P.FullSubcategory).hom T T).smul_mem a⁻¹ ha
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h1
  · intro f'
    obtain ⟨f, rfl⟩ :=
      (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_map_surjective T T f'
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_negligible C ζ P hnt hT f
    refine ⟨c, ?_⟩
    rw [hmap]
    exact (((TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_map_eq_iff _ _).2
      hc).symm

/-- Two indecomposable representations whose images in the quotient by the negligible
morphisms are isomorphic are isomorphic, unless the identity of the first is negligible. -/
theorem nonempty_iso_of_nonempty_iso_quotientFunctor_obj {T T' : P.FullSubcategory}
    (hnt : Nontrivial T.obj.V) (hT : ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj)
    (hT' : ∀ e : T'.obj ⟶ T'.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T'.obj)
    (h : 𝟙 T ∉ (TensorIdeal.negligible k P.FullSubcategory).hom T T)
    (e : (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T ≅
      (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor.obj T') :
    Nonempty (T.obj ≅ T'.obj) := by
  by_contra hiso
  apply h
  obtain ⟨f, hf⟩ :=
    (TensorIdeal.negligible k P.FullSubcategory).quotientFunctor_map_surjective T T' e.hom
  have h0 : e.hom = 0 := by
    rw [← hf, TensorIdeal.quotientFunctor_map_eq_zero_iff]
    exact mem_negligible_of_not_nonempty_iso C ζ P hnt hT hT' hiso f
  rw [← TensorIdeal.quotientFunctor_map_eq_zero_iff, CategoryTheory.Functor.map_id,
    ← e.hom_inv_id, h0, Limits.zero_comp]

end RestrictedUq

end QuantumGroup

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal] [IsSpherical (isTilting C ζ).FullSubcategory]

/-- Every morphism between indecomposable tilting modules that are not isomorphic is
negligible. -/
theorem mem_negligible_of_not_nonempty_iso {T T' : (isTilting C ζ).FullSubcategory}
    {x y : I → ℤ} (hT : IsIndecomposableTilting C ζ x T.obj)
    (hT' : IsIndecomposableTilting C ζ y T'.obj) (h : ¬ Nonempty (T ≅ T')) (f : T ⟶ T') :
    f ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T' :=
  RestrictedUq.mem_negligible_of_not_nonempty_iso C ζ (isTilting C ζ) hT.2.1.1 hT.2.1.2
    hT'.2.1.2 (fun ⟨e⟩ => h ⟨(isTilting C ζ).isoMk e⟩) f

/-- Over an algebraically closed field the identity of an indecomposable tilting module is
negligible exactly when the dimension of the module is zero. -/
theorem id_mem_negligible_iff_dim_eq_zero [IsAlgClosed k]
    {T : (isTilting C ζ).FullSubcategory} {x : I → ℤ}
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T ↔
      PivotalCategoryB.dim T = 0 :=
  RestrictedUq.id_mem_negligible_iff_dim_eq_zero C ζ (isTilting C ζ) hT.2.1.1 hT.2.1.2

/-- Over an algebraically closed field, the image in the quotient by the negligible morphisms
of an indecomposable tilting module whose identity is not negligible is a simple object: its
endomorphisms are the scalars. -/
theorem isSimpleObject_quotientFunctor_obj [IsAlgClosed k]
    {T : (isTilting C ζ).FullSubcategory} {x : I → ℤ}
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (h : 𝟙 T ∉ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T) :
    IsSimpleObject k
      ((TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).quotientFunctor.obj T) :=
  RestrictedUq.isSimpleObject_quotientFunctor_obj C ζ (isTilting C ζ) hT.2.1.1 hT.2.1.2 h

end Tilting
