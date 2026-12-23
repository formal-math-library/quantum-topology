import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.RingTheory.Smooth.Basic

/-!
# Products with a map of algebras

Let `S ⟶ A` be a map of algebras over a ring.  Its products `B ⊗ S ⟶ B ⊗ A` with algebras `B` are
base changes of each other.

## Main results

* `CommAlgCat.exists_isPushout_of_productMap`: the base changes.
* `CommAlgCat.exists_comap_eq_of_isPushout`: primes of a pushout.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open Algebra.TensorProduct (includeLeft includeRight productMap)
open scoped TensorProduct

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A B B' S S' A' T A₁ : CommAlgCat.{u} k}

/-- Two maps of algebras are a coproduct if they make the target a tensor product. -/
theorem isPushout_of_bijective_productMap {i : B ⟶ S'} {j : S ⟶ S'}
    (h : Function.Bijective (productMap i.hom j.hom)) :
    IsPushout (isInitialSelf.to B) (isInitialSelf.to S) i j := by
  have : IsIso (ofHom (productMap i.hom j.hom)) := (ConcreteCategory.isIso_iff_bijective _).2 h
  let e : (binaryCofan B S).pt ≅ S' := @asIso _ _ _ _ (ofHom (productMap i.hom j.hom)) this
  exact IsPushout.of_is_coproduct ((binaryCofanIsColimit B S).ofIsoColimit
    (BinaryCofan.ext (c' := .mk i j) e (hom_ext (Algebra.TensorProduct.productMap_left _ _))
      (hom_ext (Algebra.TensorProduct.productMap_right _ _)))) isInitialSelf

/-- The products of a map of smooth algebras with a smooth algebra. -/
theorem exists_smooth_productMap (f : S ⟶ A) [Algebra.Smooth k S] [Algebra.Smooth k A]
    (B : CommAlgCat.{u} k) [Algebra.Smooth k B] :
    ∃ (S' A' : CommAlgCat.{u} k) (i : B ⟶ S') (j : S ⟶ S') (g : S' ⟶ A') (s : A ⟶ A')
      (_ : Algebra.Smooth k S') (_ : Algebra.Smooth k A'), j ≫ g = f ≫ s ∧
        Function.Bijective (productMap i.hom j.hom) ∧
        Function.Bijective (productMap (i ≫ g).hom s.hom) := by
  have h₁ (C : CommAlgCat.{u} k) [Algebra.Smooth k C] : Algebra.Smooth k (B ⊗[k] C) :=
    .comp k B (B ⊗[k] C)
  have h₂ (C : CommAlgCat.{u} k) {l : B →ₐ[k] B ⊗[k] C} (hl : l = includeLeft) :
      Function.Bijective (productMap l includeRight) := by
    rw [hl, show productMap includeLeft includeRight = AlgHom.id k (B ⊗[k] C) by ext <;> simp]
    exact Function.bijective_id
  refine ⟨of k (B ⊗[k] S), of k (B ⊗[k] A), ofHom includeLeft, ofHom includeRight,
    ofHom (Algebra.TensorProduct.map (AlgHom.id k B) f.hom), ofHom includeRight, h₁ S, h₁ A, ?_,
    h₂ S rfl, h₂ A ?_⟩
  · ext
    simp
  · ext
    simp

variable {f : S ⟶ A} {i : B ⟶ S'} {j : S ⟶ S'} {g : S' ⟶ A'} {s : A ⟶ A'} (w : j ≫ g = f ≫ s)
  (h : Function.Bijective (productMap i.hom j.hom))
  (h' : Function.Bijective (productMap (i ≫ g).hom s.hom))

include w h h'

/-- The product with a map of algebras is a base change of it. -/
theorem isPushout_of_productMap : IsPushout f j s g := by
  refine .of_left ?_ w.symm (isPushout_of_bijective_productMap h).flip
  rw [isInitialSelf.hom_ext (isInitialSelf.to S ≫ f) (isInitialSelf.to A)]
  exact (isPushout_of_bijective_productMap h').flip

/-- **Products with a map of algebras** are base changes of each other along maps of the other
factor. -/
theorem exists_isPushout_of_productMap {i₁ : B' ⟶ T} {j₁ : S ⟶ T} {g₁ : T ⟶ A₁} {s₁ : A ⟶ A₁}
    (w₁ : j₁ ≫ g₁ = f ≫ s₁) (h₁ : Function.Bijective (productMap i₁.hom j₁.hom))
    (h₁' : Function.Bijective (productMap (i₁ ≫ g₁).hom s₁.hom)) (r : B ⟶ B') :
    ∃ (q : S' ⟶ T) (t : A' ⟶ A₁), IsPushout r i i₁ q ∧ IsPushout g q t g₁ ∧
      (i ≫ g) ≫ t = r ≫ i₁ ≫ g₁ ∧ s ≫ t = s₁ := by
  have p := isPushout_of_bijective_productMap h
  obtain ⟨q, hiq, hjq⟩ := p.exists_desc (r ≫ i₁) j₁ (isInitialSelf.hom_ext _ _)
  obtain ⟨t, hit, hst⟩ := (isPushout_of_bijective_productMap h').exists_desc (r ≫ i₁ ≫ g₁) s₁
    (isInitialSelf.hom_ext _ _)
  refine ⟨q, t, .of_left ?_ hiq.symm p, .of_top ?_ (p.hom_ext ?_ ?_)
    (isPushout_of_productMap w h h'), hit, hst⟩
  · rw [isInitialSelf.hom_ext (isInitialSelf.to B ≫ r) (isInitialSelf.to B'), hjq]
    exact isPushout_of_bijective_productMap h₁
  · rw [hjq, hst]
    exact isPushout_of_productMap w₁ h₁ h₁'
  · rw [← Category.assoc, hit, reassoc_of% hiq]
  · rw [reassoc_of% w, hst, reassoc_of% hjq, w₁]

omit w h h'

/-- Primes of a pushout of algebras with given images. -/
theorem exists_comap_eq_of_isPushout {r : B ⟶ B'} {i : B ⟶ S} {i' : B' ⟶ T} {q : S ⟶ T}
    (sq : IsPushout r i i' q) {y : PrimeSpectrum B'} {p : PrimeSpectrum S}
    (h : y.comap r.hom.toRingHom = p.comap i.hom.toRingHom) :
    ∃ z : PrimeSpectrum T, z.comap q.hom.toRingHom = p := by
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
    ((sq.op.map (algSpec (CommRingCat.of k))).map (Over.forget _)) p y h.symm
  exact ⟨z, hz⟩

end CommAlgCat
