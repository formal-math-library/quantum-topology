/-
Direct summands of tensor products with a negligible tilting module are negligible.
-/
import Canon.Tilting.Category
import Canon.TensorCat.NegligibleIdeal
import Canon.Lemmas.Hopf.FDRepBlocks

/-!
# Summands of tensor products with a negligible object

* `CategoryTheory.TensorIdeal.id_mem_of_comp_eq_id`: if the identity of an object `M` of a
  linear monoidal category belongs to a tensor ideal, so does the identity of every retract of
  a tensor product `M ⊗ N`.
* `Tilting.id_mem_negligible_of_iso_prod`: a tilting module that is a direct summand of a
  tensor product `M ⊗ N` of tilting modules, with the identity of `M` negligible, has a
  negligible identity.
-/

universe w v u

namespace CategoryTheory.TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If the identity of an object `M` belongs to a tensor ideal, then so does the identity of
every retract `T` of a tensor product `M ⊗ N`: it is the composite of `T ⟶ M ⊗ N`, of
`𝟙 M ⊗ 𝟙 N` and of `M ⊗ N ⟶ T`. -/
theorem id_mem_of_comp_eq_id (J : TensorIdeal k C) {T M N : C} (hM : 𝟙 M ∈ J.hom M M)
    (ι : T ⟶ M ⊗ N) (π : M ⊗ N ⟶ T) (h : ι ≫ π = 𝟙 T) : 𝟙 T ∈ J.hom T T := by
  have h1 : 𝟙 (M ⊗ N) ∈ J.hom (M ⊗ N) (M ⊗ N) := by
    have h0 := (J.tensor_mem hM (𝟙 N)).1
    rwa [id_tensorHom_id] at h0
  have h2 := (J.comp_mem h1 π ι).2
  rw [Category.id_comp] at h2
  have h3 := (J.comp_mem h2 (𝟙 T) ι).1
  rwa [h] at h3

end CategoryTheory.TensorIdeal

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]

/-- A tilting module `T` that is a direct summand of a tensor product `M ⊗ N` of tilting
modules, where the identity of `M` is negligible, has a negligible identity: the negligible
morphisms of the tilting modules are a tensor ideal. -/
theorem id_mem_negligible_of_iso_prod {T M N : (isTilting C ζ).FullSubcategory}
    {R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (e : M.obj ⊗ N.obj ≅ Hopf.FDRep.prod T.obj R)
    (hM : 𝟙 M ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom M M) :
    𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T := by
  obtain ⟨ι, π, hιπ⟩ : ∃ (ι : T.obj ⟶ Hopf.FDRep.prod T.obj R)
      (π : Hopf.FDRep.prod T.obj R ⟶ T.obj), ι ≫ π = 𝟙 T.obj :=
    ⟨(Hopf.FDRep.prodBicone T.obj R).inl, (Hopf.FDRep.prodBicone T.obj R).fst,
      (Hopf.FDRep.prodBicone T.obj R).inl_fst⟩
  refine (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).id_mem_of_comp_eq_id hM
    (N := N) (ObjectProperty.homMk (ι ≫ e.inv)) (ObjectProperty.homMk (e.hom ≫ π)) ?_
  refine ObjectProperty.hom_ext _ ?_
  change (ι ≫ e.inv) ≫ e.hom ≫ π = 𝟙 T.obj
  rw [Category.assoc, e.inv_hom_id_assoc, hιπ]

end Tilting
