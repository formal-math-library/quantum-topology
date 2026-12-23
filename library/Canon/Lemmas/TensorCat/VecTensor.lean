import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.Vec
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The tensor product of finite-dimensional vector spaces as a functor of two variables

Facts about Mathlib's category `FGModuleCat k` of finite-dimensional vector spaces over a
field `k` and its tensor product functor `tensor (FGModuleCat.{u} k)`, stated over Mathlib alone:

* the tensor product of morphisms induces isomorphisms
  `Hom(V, V') ⊗ₖ Hom(W, W') ≃ Hom(V ⊗ W, V' ⊗ W')`;
* every object is a finite direct sum of copies of `k ⊗ k`;
* the dimension of a finite direct sum is the sum of the dimensions.

The restrictions of the tensor product to full subcategories in its two variables serve as
small models: a restriction to two classes of spaces of fixed dimensions `d` and `d'` still
induces isomorphisms on tensor products of morphism spaces; it generates all of
`FGModuleCat k` under finite direct sums when both classes contain the line `k`, and does
not when `d * d' ≠ 1`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [Field k]

/-- The morphisms between two finite-dimensional vector spaces, as the space of linear maps. -/
noncomputable def fgHomLinearEquiv (V V' : FGModuleCat.{u} k) : (V ⟶ V') ≃ₗ[k] (V →ₗ[k] V') :=
  InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv

/-- `fgHomLinearEquiv` sends a morphism to its underlying linear map. -/
theorem fgHomLinearEquiv_apply (V V' : FGModuleCat.{u} k) (f : V ⟶ V') :
    fgHomLinearEquiv k V V' f = f.hom.hom :=
  rfl

/-- The category of finite-dimensional vector spaces has finite biproducts. -/
theorem fgModuleCat_hasFiniteBiproducts : HasFiniteBiproducts (FGModuleCat.{u} k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- For finite-dimensional vector spaces, `f ⊗ g ↦ f ⊗ g` is a linear isomorphism from
`Hom(V, V') ⊗ₖ Hom(W, W')` onto `Hom(V ⊗ W, V' ⊗ W')`. -/
theorem fgModuleCat_tensor_exists_homEquiv (V V' W W' : FGModuleCat.{u} k) :
    ∃ e : (TensorProduct k (V ⟶ V') (W ⟶ W')) ≃ₗ[k]
        ((tensor (FGModuleCat.{u} k)).obj (V, W) ⟶ (tensor (FGModuleCat.{u} k)).obj (V', W')),
      ∀ (f : V ⟶ V') (g : W ⟶ W'),
        e (TensorProduct.tmul k f g) = (tensor (FGModuleCat.{u} k)).map (Prod.mkHom f g) := by
  refine ⟨(TensorProduct.congr (fgHomLinearEquiv k V V') (fgHomLinearEquiv k W W')).trans
    ((homTensorHomEquiv k V W V' W').trans (fgHomLinearEquiv k (V ⊗ W) (V' ⊗ W')).symm), ?_⟩
  intro f g
  apply (fgHomLinearEquiv k (V ⊗ W) (V' ⊗ W')).injective
  simp
  rfl

/-- Every finite-dimensional vector space is a finite direct sum of copies of `k ⊗ k`. -/
theorem fgModuleCat_exists_biproduct_unit (Z : FGModuleCat.{u} k) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n =>
        tensorObj (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k))),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨b, hb, hpt⟩ := exists_bicone_of_iso
    (fun _ : Fin (Module.finrank k Z) => (λ_ (𝟙_ (FGModuleCat.{u} k))).symm)
    (fgModuleCatBasisBicone Z) (fgModuleCatBasisBiconeIsBilimit Z)
  exact ⟨_, b, hb, ⟨eqToIso hpt⟩⟩

/-- The dimension of a finite direct sum of finite-dimensional vector spaces is the sum of
the dimensions of the summands. -/
theorem fgModuleCat_finrank_bicone_pt {n : ℕ} {F : Fin n → FGModuleCat.{u} k} (b : Bicone F)
    (hb : b.IsBilimit) : Module.finrank k b.pt = ∑ i, Module.finrank k (F i) := by
  classical
  let L : b.pt →ₗ[k] (∀ i, F i) := LinearMap.pi fun i => (b.π i).hom.hom
  let R : (∀ i, F i) →ₗ[k] b.pt := ∑ i, (b.ι i).hom.hom ∘ₗ LinearMap.proj i
  have hself : ∀ i (x : F i), (b.π i).hom.hom ((b.ι i).hom.hom x) = x := by
    intro i x
    have h := congrArg (fun f => (fgHomLinearEquiv k _ _ f) x) (bicone_ι_π_self b i)
    exact h
  have hne : ∀ i j, i ≠ j → ∀ x : F i, (b.π j).hom.hom ((b.ι i).hom.hom x) = 0 := by
    intro i j hij x
    have h := congrArg (fun f => (fgHomLinearEquiv k _ _ f) x) (bicone_ι_π_ne b hij)
    exact h
  have htot : ∀ z : b.pt, ∑ i, (b.ι i).hom.hom ((b.π i).hom.hom z) = z := by
    intro z
    have h := congrArg (fun f => (fgHomLinearEquiv k _ _ f) z) (IsBilimit.total hb)
    simp only [map_sum, LinearMap.sum_apply] at h
    exact h
  have hLR : L ∘ₗ R = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun j => ?_
    simp only [L, R, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, map_sum, LinearMap.id_apply]
    rw [Finset.sum_eq_single j]
    · exact hself j (x j)
    · intro i _ hij
      exact hne i j hij (x i)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hRL : R ∘ₗ L = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    simp only [L, R, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.id_apply]
    exact htot z
  have e : b.pt ≃ₗ[k] (∀ i, F i) := LinearEquiv.ofLinearMap L R hLR hRL
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- The identity of the unit object `k` is not zero. -/
theorem fgModuleCat_id_unit_ne_zero : 𝟙 (𝟙_ (FGModuleCat.{u} k)) ≠ 0 := by
  intro h
  have h0 := (fgModuleCat_isZero_iff_finrank _).mp ((IsZero.iff_id_eq_zero _).mpr h)
  exact one_ne_zero ((Module.finrank_self k).symm.trans h0)

/-- The morphisms between two one-dimensional vector spaces form a one-dimensional space. -/
theorem fgModuleCat_nonempty_hom_linearEquiv {L L' : FGModuleCat.{u} k}
    (h : Module.finrank k L = 1) (h' : Module.finrank k L' = 1) :
    Nonempty ((L ⟶ L') ≃ₗ[k] k) := by
  have h1 : Module.finrank k (L →ₗ[k] L') = Module.finrank k k := by
    rw [Module.finrank_linearMap, h, h', Module.finrank_self, mul_one]
  obtain ⟨φ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h1
  exact ⟨(fgHomLinearEquiv k L L').trans φ⟩

/-- The line `k` is a retract of every finite-dimensional vector space of non-zero
dimension. -/
theorem fgModuleCat_exists_retract_field (V : FGModuleCat.{u} k)
    (hV : Module.finrank k V ≠ 0) :
    ∃ (s : FGModuleCat.of k k ⟶ V) (r : V ⟶ FGModuleCat.of k k),
      s ≫ r = 𝟙 (FGModuleCat.of k k) :=
  ⟨(fgModuleCatBasisBicone V).ι ⟨0, Nat.pos_of_ne_zero hV⟩,
    (fgModuleCatBasisBicone V).π ⟨0, Nat.pos_of_ne_zero hV⟩,
    bicone_ι_π_self (fgModuleCatBasisBicone V) _⟩

/-- Every finite-dimensional vector space is a retract of a finite direct sum of copies of
any given space of non-zero dimension. -/
theorem fgModuleCat_exists_retract_biproduct (W Z : FGModuleCat.{u} k)
    (hW : Module.finrank k W ≠ 0) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n => W), Nonempty b.IsBilimit ∧
      ∃ (i : Z ⟶ b.pt) (r : b.pt ⟶ Z), i ≫ r = 𝟙 Z := by
  have := fgModuleCat_hasFiniteBiproducts k
  obtain ⟨s, r, hsr⟩ := fgModuleCat_exists_retract_field k W hW
  exact ⟨Module.finrank k Z, biproduct.bicone fun _ => W, ⟨biproduct.isBilimit _⟩,
    exists_retract_of_bicone (fun _ => s) (fun _ => r) (fun _ => hsr)
      (fgModuleCatBasisBicone Z) (fgModuleCatBasisBiconeIsBilimit Z) _⟩

section Restriction

variable (P Q : ObjectProperty (FGModuleCat.{u} k))

/-- The tensor product of finite-dimensional vector spaces, restricted in its two variables
to full subcategories, still induces isomorphisms on tensor products of morphism spaces. -/
theorem fgModuleCat_tensor_restrict_exists_homEquiv (X X' : P.FullSubcategory)
    (Y Y' : Q.FullSubcategory) :
    ∃ e : (TensorProduct k (X ⟶ X') (Y ⟶ Y')) ≃ₗ[k]
        (((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X, Y) ⟶
          ((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (TensorProduct.tmul k f g) =
        ((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).map (Prod.mkHom f g) :=
  exists_homEquiv_restrict (tensor (FGModuleCat.{u} k)) (fgModuleCat_tensor_exists_homEquiv k)
    P Q X X' Y Y'

/-- If the spaces of the first class have dimension `d` and those of the second have
dimension `d'`, the tensor product of a space of the first class with one of the second has
dimension `d * d'`. -/
theorem fgModuleCat_tensor_restrict_finrank_obj {d d' : ℕ}
    (hP : ∀ V, P V → Module.finrank k V = d) (hQ : ∀ V, Q V → Module.finrank k V = d')
    (X : P.FullSubcategory) (Y : Q.FullSubcategory) :
    Module.finrank k (((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X, Y)) = d * d' := by
  have h : Module.finrank k (tensorObj X.obj Y.obj : FGModuleCat.{u} k) =
      Module.finrank k X.obj * Module.finrank k Y.obj := Module.finrank_tensorProduct
  rw [hP _ X.property, hQ _ Y.property] at h
  exact h

/-- If the two classes contain the line `k`, every finite-dimensional vector space is a
finite direct sum of tensor products of a space of the first class with one of the second. -/
theorem fgModuleCat_tensor_restrict_exists_biproduct (hP : P (𝟙_ (FGModuleCat.{u} k)))
    (hQ : Q (𝟙_ (FGModuleCat.{u} k))) (Z : FGModuleCat.{u} k) :
    ∃ (n : ℕ) (X : Fin n → P.FullSubcategory) (Y : Fin n → Q.FullSubcategory)
      (b : Bicone fun i => ((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨n, b, hb, hZ⟩ := fgModuleCat_exists_biproduct_unit k Z
  exact ⟨n, fun _ => ⟨_, hP⟩, fun _ => ⟨_, hQ⟩, b, hb, hZ⟩

/-- If the spaces of the first class have dimension `d`, those of the second have dimension
`d'`, and `d * d' ≠ 1`, then the line `k` is not a finite direct sum of tensor products of a
space of the first class with one of the second. -/
theorem fgModuleCat_tensor_restrict_not_exists_biproduct {d d' : ℕ}
    (hP : ∀ V, P V → Module.finrank k V = d) (hQ : ∀ V, Q V → Module.finrank k V = d')
    (hd : d * d' ≠ 1) :
    ¬ ∃ (n : ℕ) (X : Fin n → P.FullSubcategory) (Y : Fin n → Q.FullSubcategory)
      (b : Bicone fun i => ((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  rintro ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩
  have h1 := (FGModuleCat.isoToLinearEquiv e).finrank_eq
  rw [fgModuleCat_finrank_bicone_pt k b hb] at h1
  simp only [fgModuleCat_tensor_restrict_finrank_obj k P Q hP hQ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  exact hd (Nat.eq_one_of_mul_eq_one_left (h1.trans (Module.finrank_self k)))

/-- If the second class contains the line `k`, every space of the first class is isomorphic
to the tensor product of a space of the first class with one of the second. -/
theorem fgModuleCat_tensor_restrict_exists_iso (hQ : Q (𝟙_ (FGModuleCat.{u} k)))
    (Z : FGModuleCat.{u} k) (hZ : P Z) :
    ∃ (X : P.FullSubcategory) (Y : Q.FullSubcategory),
      Nonempty (((P.ι.prod Q.ι) ⋙ tensor (FGModuleCat.{u} k)).obj (X, Y) ≅ Z) :=
  ⟨⟨Z, hZ⟩, ⟨_, hQ⟩, ⟨ρ_ Z⟩⟩

/-- A full subcategory of finite-dimensional vector spaces all of whose objects have
dimension zero consists of zero objects. -/
theorem fgModuleCat_fullSubcategory_isZero (hP : ∀ V, P V → Module.finrank k V = 0)
    (Z : P.FullSubcategory) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact (IsZero.iff_id_eq_zero _).mp
    ((fgModuleCat_isZero_iff_finrank Z.obj).mpr (hP _ Z.property))

/-- A full subcategory of finite-dimensional vector spaces none of whose objects has
dimension zero has no zero object, hence no finite biproducts. -/
theorem fgModuleCat_fullSubcategory_not_hasFiniteBiproducts
    (hP : ∀ V, P V → Module.finrank k V ≠ 0) : ¬ HasFiniteBiproducts P.FullSubcategory := by
  intro h
  have hzero := hasZeroObject_of_hasFiniteBiproducts P.FullSubcategory
  obtain ⟨Z, hz⟩ := hzero.zero
  have hz' : IsZero Z.obj := by
    rw [IsZero.iff_id_eq_zero]
    exact congrArg (fun f => f.hom) (hz.eq_of_src (𝟙 _) 0)
  exact hP _ Z.property ((fgModuleCat_isZero_iff_finrank Z.obj).mp hz')

end Restriction

end TensorCat
