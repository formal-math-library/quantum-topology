import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Basic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.InjectiveFunctor
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Natural retractions of injective functors on algebras of finite type

An injective functor `I` on algebras of finite type that is injective on the maps of étale covers
has, for every étale cover `A → B`, a retraction of `I(E) → I(E ⊗[A] B)` that is natural in the
`A`-algebra `E`.
-/

universe u

open CategoryTheory TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra.FiniteType k A]
  [Algebra A B]
  [Algebra.FiniteType A B]

/-- The structure map of an algebra under `A`. -/
abbrev underAlgebra (E : Under (FGAlgCat.of k A)) : Algebra A E.right.obj :=
  E.hom.hom.hom.toRingHom.toAlgebra

attribute [local instance] underAlgebra

instance (E : Under (FGAlgCat.of k A)) : IsScalarTower k A E.right.obj :=
  .of_algebraMap_eq fun x ↦ (E.hom.hom.hom.commutes x).symm

instance (E : Under (FGAlgCat.of k A)) : Algebra.FiniteType k (E.right.obj ⊗[A] B) :=
  .trans (S := E.right.obj) inferInstance inferInstance

/-- A map under `A` is a map of `A`-algebras. -/
def underAlgHom {E E' : Under (FGAlgCat.of k A)} (f : E ⟶ E') : E.right.obj →ₐ[A] E'.right.obj :=
  { f.right.hom.hom with commutes' a := congr_arg (fun f ↦ f.hom.hom a) (Under.w f) }

/-- The base change to `B` of a map under `A`. -/
noncomputable def underTensorMap {E E' : Under (FGAlgCat.of k A)} (f : E ⟶ E') :
    E.right.obj ⊗[A] B →ₐ[k] E'.right.obj ⊗[A] B :=
  (Algebra.TensorProduct.map (underAlgHom A f) (AlgHom.id A B)).restrictScalars k

/-- The base change to `B` of the algebras under `A`. -/
noncomputable def underTensor : Under (FGAlgCat.of k A) ⥤ FGAlgCat.{u} k where
  obj E := FGAlgCat.of k (E.right.obj ⊗[A] B)
  map f := FGAlgCat.ofHom (underTensorMap A B f)
  map_id E := by
    have h : Algebra.TensorProduct.map (underAlgHom A (𝟙 E)) (AlgHom.id A B) = AlgHom.id A _ :=
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    exact congr_arg (fun f ↦ FGAlgCat.ofHom (f.restrictScalars k)) h
  map_comp f g := by
    have h : Algebra.TensorProduct.map (underAlgHom A (f ≫ g)) (AlgHom.id A B) =
        (Algebra.TensorProduct.map (underAlgHom A g) (AlgHom.id A B)).comp
          (Algebra.TensorProduct.map (underAlgHom A f) (AlgHom.id A B)) :=
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    exact congr_arg (fun f ↦ FGAlgCat.ofHom (f.restrictScalars k)) h

/-- The inclusion of an algebra in its base change. -/
noncomputable def underTensorUnit : Under.forget (FGAlgCat.of k A) ⟶ underTensor (k := k) A B where
  app E := FGAlgCat.ofHom (R := E.right.obj) Algebra.TensorProduct.includeLeft
  naturality E E' f := by
    ext x
    rfl

instance (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [Algebra.FiniteType k E] :
    Algebra.FiniteType k (E ⊗[A] B) :=
  .trans (S := E) inferInstance inferInstance

/-- An algebra over `A` as an object under `A`. -/
abbrev underOf (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    [Algebra.FiniteType k E] : Under (FGAlgCat.of k A) :=
  Under.mk (FGAlgCat.ofHom (IsScalarTower.toAlgHom k A E))

/-- The comparison of two structures of an `A`-algebra. -/
def toUnderOf (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    [Algebra.FiniteType k E] : E →ₐ[A] (underOf (k := k) A E).right.obj :=
  { AlgHom.id k E with commutes' _ := rfl }

lemma exists_retraction_of_injective (I : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u}) [Injective I]
    (hI : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra k R] [Algebra R S]
      [Algebra k S] [IsScalarTower k R S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
      [Algebra.Etale R S] [Module.FaithfullyFlat R S],
      Function.Injective (I.map (FGAlgCat.ofHom (IsScalarTower.toAlgHom k R S))))
    [Algebra.Etale A B] [Module.FaithfullyFlat A B] :
    ∃ ρ : ∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E], I.obj (FGAlgCat.of k (E ⊗[A] B)) →+ I.obj (FGAlgCat.of k E),
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E] (x : I.obj (FGAlgCat.of k E)),
        ρ E (I.map (FGAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))) x) = x) ∧
      ∀ (E E' : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
        [Algebra.FiniteType k E] [CommRing E'] [Algebra k E'] [Algebra A E'] [IsScalarTower k A E']
        [Algebra.FiniteType k E'] (f : E →ₐ[A] E') (x : I.obj (FGAlgCat.of k (E ⊗[A] B))),
        I.map (FGAlgCat.ofHom (f.restrictScalars k)) (ρ E x) =
          ρ E' (I.map (FGAlgCat.ofHom
            ((Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars k)) x) := by
  obtain ⟨ρ, hρ⟩ := exists_natural_retraction I (underTensorUnit (k := k) A B) fun E ↦
    hI E.right.obj (E.right.obj ⊗[A] B)
  let e (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
      [Algebra.FiniteType k E] : E ⊗[A] B →ₐ[k] (underOf (k := k) A E).right.obj ⊗[A] B :=
    (Algebra.TensorProduct.map (toUnderOf A E) (AlgHom.id A B)).restrictScalars k
  refine ⟨fun E _ _ _ _ _ ↦ (ρ.app (underOf A E)).hom.comp (I.map (FGAlgCat.ofHom (e E))).hom,
    ?_, ?_⟩
  · intro E _ _ _ _ _ x
    have h : FGAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k) (R := A) (A := E)
          (B := B)) ≫ FGAlgCat.ofHom (e E) = (underTensorUnit A B).app (underOf A E) := by
      ext x
      rfl
    have h1 := ConcreteCategory.congr_hom (congr_app hρ (underOf A E)) x
    have h2 := congr_arg (fun f ↦ I.map f x) h
    simp only [I.map_comp] at h2
    exact (congr_arg (ρ.app (underOf A E)) h2).trans h1
  · intro E E' _ _ _ _ _ _ _ _ _ _ f x
    let g : underOf (k := k) A E ⟶ underOf A E' :=
      Under.homMk (FGAlgCat.ofHom (f.restrictScalars k)) (by ext x; exact f.commutes x)
    have h0 : (Algebra.TensorProduct.map (toUnderOf (k := k) A E') (AlgHom.id A B)).comp
        (Algebra.TensorProduct.map f (AlgHom.id A B)) =
        (Algebra.TensorProduct.map (underAlgHom A g) (AlgHom.id A B)).comp
          (Algebra.TensorProduct.map (toUnderOf A E) (AlgHom.id A B)) :=
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    have h : FGAlgCat.ofHom ((Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars k) ≫
        FGAlgCat.ofHom (e E') = FGAlgCat.ofHom (e E) ≫ (underTensor A B).map g :=
      congr_arg (fun f : E ⊗[A] B →ₐ[A] (underOf (k := k) A E').right.obj ⊗[A] B ↦
        FGAlgCat.ofHom (f.restrictScalars k)) h0
    have h1 := NatTrans.naturality_apply ρ g (I.map (FGAlgCat.ofHom (e E)) x)
    have h2 : I.map (FGAlgCat.ofHom (e E')) (I.map (FGAlgCat.ofHom
        ((Algebra.TensorProduct.map f (AlgHom.id A B)).restrictScalars k)) x) =
        I.map ((underTensor A B).map g) (I.map (FGAlgCat.ofHom (e E)) x) := by
      rw [← ConcreteCategory.comp_apply, ← I.map_comp, h]
      exact ConcreteCategory.congr_hom
        (I.map_comp (FGAlgCat.ofHom (e E)) ((underTensor A B).map g)) x
    exact h1.symm.trans (congr_arg (ρ.app (underOf A E')) h2).symm

end StatementNotions.EtaleCohomology
