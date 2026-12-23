import Canon.Lemmas.TensorCat.VecTensor
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Families of objects of a linear category indexed by a type

For a type `I` and a `k`-linear category `C`, the functors from the discrete category on `I`
to `C` are the families of objects of `C` indexed by `I`, and the natural transformations
between them are the families of morphisms.  This file is stated over Mathlib alone.

* `TensorCat.discreteHomLinearEquiv`: the morphisms between two families, as the product of
  the spaces of morphisms between their members.
* `TensorCat.exists_homEquiv_discrete`: for finite index types `I` and `J`, linear
  isomorphisms `Hom(F i, F' i) ⊗ₖ Hom(G j, G' j) ≃ Hom(H (i, j), H' (i, j))` for all `(i, j)`
  assemble to a linear isomorphism `Hom(F, F') ⊗ₖ Hom(G, G') ≃ Hom(H, H')`, because the
  tensor product commutes with finite products.
* For families of finite-dimensional vector spaces: two families with the same dimensions
  are isomorphic (`TensorCat.fgModuleCat_discrete_nonempty_iso`), and a family whose
  dimensions are the sums of those of finitely many families is their direct sum
  (`TensorCat.fgModuleCat_discrete_exists_bicone`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u u₁ u₂ u₃ uI uJ

section Hom

variable {k : Type w} [CommRing k] {I : Type uI} {J : Type uJ}
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- The morphisms between two families of objects are the families of morphisms. -/
def discreteHomLinearEquiv (F F' : Discrete I ⥤ C) :
    (F ⟶ F') ≃ₗ[k] ∀ i, (F.obj ⟨i⟩ ⟶ F'.obj ⟨i⟩) where
  toFun α i := α.app ⟨i⟩
  invFun f := Discrete.natTrans fun i => f i.as
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := by
    ext ⟨i⟩
    rfl
  right_inv f := rfl

/-- Isomorphisms on tensor products of morphism spaces, given for each pair of indices,
assemble to an isomorphism on the tensor product of the spaces of morphisms of families over
finite index types. -/
theorem exists_homEquiv_discrete [Finite I] [Finite J] {F F' : Discrete I ⥤ C}
    {G G' : Discrete J ⥤ D} {H H' : Discrete (I × J) ⥤ E}
    (e : ∀ p : I × J, ((F.obj ⟨p.1⟩ ⟶ F'.obj ⟨p.1⟩) ⊗[k] (G.obj ⟨p.2⟩ ⟶ G'.obj ⟨p.2⟩)) ≃ₗ[k]
      (H.obj ⟨p⟩ ⟶ H'.obj ⟨p⟩)) :
    ∃ ε : ((F ⟶ F') ⊗[k] (G ⟶ G')) ≃ₗ[k] (H ⟶ H'),
      ∀ (α : F ⟶ F') (β : G ⟶ G') (p : I × J),
        (ε (α ⊗ₜ[k] β)).app ⟨p⟩ = e p (α.app ⟨p.1⟩ ⊗ₜ[k] β.app ⟨p.2⟩) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  let A : I → Type v := fun i => (F.obj ⟨i⟩ ⟶ F'.obj ⟨i⟩)
  let B : J → Type v := fun j => (G.obj ⟨j⟩ ⟶ G'.obj ⟨j⟩)
  let sw : (∀ j, ∀ i, A i ⊗[k] B j) ≃ₗ[k] ∀ p : I × J, A p.1 ⊗[k] B p.2 :=
    { toFun := fun f p => f p.2 p.1
      invFun := fun g j i => g (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(TensorProduct.congr (discreteHomLinearEquiv F F')
    (discreteHomLinearEquiv G G')).trans ((piRight k k (∀ i, A i) B).trans
      ((LinearEquiv.piCongrRight fun j => piLeft k (B j) A).trans
        (sw.trans ((LinearEquiv.piCongrRight e).trans (discreteHomLinearEquiv H H').symm)))),
    fun α β p => ?_⟩
  simp [discreteHomLinearEquiv, sw, A, B]

end Hom

section Vec

variable (k : Type u) [Field k] {K : Type uI}

/-- Families of objects of a preadditive category with finite biproducts have finite
biproducts. -/
theorem discrete_functor_hasFiniteBiproducts (K : Type uI) (E : Type u₃) [Category.{v} E]
    [Preadditive E] [HasFiniteBiproducts E] : HasFiniteBiproducts (Discrete K ⥤ E) :=
  have : HasFiniteProducts (Discrete K ⥤ E) := ⟨fun _ => inferInstance⟩
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The dimension of a finite-dimensional vector space given by cases. -/
theorem fgModuleCat_finrank_ite (c : Prop) [Decidable c] (A B : FGModuleCat.{u} k) :
    Module.finrank k (if c then A else B : FGModuleCat.{u} k) =
      if c then Module.finrank k A else Module.finrank k B := by
  by_cases h : c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- Two families of finite-dimensional vector spaces with the same dimensions are
isomorphic. -/
theorem fgModuleCat_discrete_nonempty_iso {Z Z' : Discrete K ⥤ FGModuleCat.{u} k}
    (h : ∀ q, Module.finrank k (Z.obj ⟨q⟩) = Module.finrank k (Z'.obj ⟨q⟩)) :
    Nonempty (Z ≅ Z') := by
  have hq : ∀ q : Discrete K, Nonempty (Z.obj q ≅ Z'.obj q) := fun q =>
    ⟨(FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h q.as)).some.toFGModuleCatIso⟩
  exact ⟨Discrete.natIso fun q => (hq q).some⟩

/-- A family of finite-dimensional vector spaces whose dimensions are the sums of the
dimensions of finitely many families is the direct sum of these families. -/
theorem fgModuleCat_discrete_exists_bicone {n : ℕ}
    (L : Fin n → (Discrete K ⥤ FGModuleCat.{u} k)) (Z : Discrete K ⥤ FGModuleCat.{u} k)
    (h : ∀ q, Module.finrank k (Z.obj ⟨q⟩) = ∑ a, Module.finrank k ((L a).obj ⟨q⟩)) :
    ∃ b : Bicone L, Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  have := fgModuleCat_hasFiniteBiproducts k
  have := discrete_functor_hasFiniteBiproducts K (FGModuleCat.{u} k)
  refine ⟨biproduct.bicone L, ⟨biproduct.isBilimit L⟩,
    fgModuleCat_discrete_nonempty_iso k fun q => ?_⟩
  rw [h q]
  let c : Bicone fun a => (L a).obj ⟨q⟩ :=
    { pt := (biproduct.bicone L).pt.obj ⟨q⟩
      π := fun a => ((biproduct.bicone L).π a).app ⟨q⟩
      ι := fun a => ((biproduct.bicone L).ι a).app ⟨q⟩
      ι_π := fun a a' => by
        rw [← NatTrans.comp_app, (biproduct.bicone L).ι_π]
        split_ifs with haa
        · subst haa
          rfl
        · rfl }
  refine fgModuleCat_finrank_bicone_pt k c (isBilimitOfTotal c ?_)
  have ht := congrArg (fun φ : (⨁ L) ⟶ (⨁ L) => φ.app (⟨q⟩ : Discrete K))
    (biproduct.total (f := L))
  simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at ht
  exact ht

/-- A function with natural number values on a finite type is the count of the fibres of a
map from an initial segment of the natural numbers. -/
theorem exists_fin_map_card_fiber [Finite K] [DecidableEq K] (d : K → ℕ) :
    ∃ (n : ℕ) (c : Fin n → K), ∀ q, ∑ a, (if c a = q then 1 else 0) = d q := by
  have := Fintype.ofFinite K
  let eqv : Fin (Fintype.card (Σ q : K, Fin (d q))) ≃ Σ q : K, Fin (d q) :=
    (Fintype.equivFin _).symm
  refine ⟨_, fun a => (eqv a).1, fun q => ?_⟩
  rw [Fintype.sum_equiv eqv (fun a => if (eqv a).1 = q then 1 else 0)
    (fun s : Σ q : K, Fin (d q) => if s.1 = q then 1 else 0) fun _ => rfl, Fintype.sum_sigma,
    Finset.sum_eq_single q (fun q' _ hq' => by simp [hq'])
      (fun hq => absurd (Finset.mem_univ q) hq)]
  simp

end Vec

end TensorCat
