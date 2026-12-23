import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Universal arrows from duality

Let `D` be contravariant functors of two categories with transformations `A ⟶ D D A`.  If `L` is
left adjoint to `R`, and `G` is `D L D` on a class of objects, then an object `K` with
`D K ≅ R (D M)` is universal for the maps from `M` to the values of `G` on this class, as far as
duality is bijective on the maps in question.

## Main results

* `SatakeTheory.bijective_duality_map`: duality is bijective on maps between reflexive objects.
* `SatakeTheory.exists_universalArrow_of_duality`: the universal arrow.
-/

open CategoryTheory Opposite

namespace SatakeTheory

section Reflexive

variable {A : Type*} [Category* A] {D : Aᵒᵖ ⥤ A} (β : 𝟭 A ⟶ D.rightOp ⋙ D)

include β in
/-- Duality is injective on the maps into an object embedded in its double dual. -/
theorem injective_map_op_of_mono (x : A) {y : A} [Mono (β.app y)] :
    Function.Injective fun f : x ⟶ y => D.map f.op := fun f g h => by
  have hf := β.naturality f
  have hg := β.naturality g
  rw [← cancel_mono (β.app y)]
  refine hf.trans (Eq.trans ?_ hg.symm)
  exact congrArg (fun t => β.app x ≫ D.map (Quiver.Hom.op t)) h

/-- Duality is bijective on maps between reflexive objects. -/
theorem bijective_duality_map {x y : A} (hx : IsIso (β.app x)) (hy : IsIso (β.app y))
    (hDx : IsIso (β.app (D.obj (op x)))) :
    Function.Bijective fun f : x ⟶ y => D.map f.op := by
  refine ⟨injective_map_op_of_mono β x, fun h => ?_⟩
  let f : x ⟶ y := β.app x ≫ D.map h.op ≫ inv (β.app y)
  refine ⟨f, injective_map_op_of_mono β _ ?_⟩
  have hf : f ≫ β.app y = β.app x ≫ D.map (D.map f.op).op := β.naturality f
  rw [← cancel_epi (β.app x)]
  exact hf.symm.trans (by simp [f])

end Reflexive

variable {A B : Type*} [Category* A] [Category* B] {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} {L G : B ⥤ A}
  {R : A ⥤ B}

/-- **Duality turns a right adjoint into a left adjoint.** -/
theorem exists_universalArrow_of_duality (adj : L ⊣ R) (P : ObjectProperty B)
    (α : P.ι.op ⋙ DB ⋙ L ≅ P.ι.op ⋙ G.op ⋙ DA) {M : A} {K : B} (hK : P K)
    (κ : R.obj (DA.obj (op M)) ≅ DB.obj (op K))
    (hB : ∀ N, P N → Function.Bijective fun φ : K ⟶ N => DB.map φ.op)
    (hA : ∀ N, P N → Function.Bijective fun φ : M ⟶ G.obj N => DA.map φ.op) :
    ∃ η : M ⟶ G.obj K, ∀ N, P N → Function.Bijective fun φ : K ⟶ N => η ≫ G.map φ := by
  let t (N : P.FullSubcategory) (φ : K ⟶ N.obj) : DA.obj (op (G.obj N.obj)) ⟶ DA.obj (op M) :=
    α.inv.app (op N) ≫ (adj.homEquiv _ _).symm (DB.map φ.op ≫ κ.inv)
  have ht : ∀ N, Function.Bijective (t N) := fun N =>
    (((Equiv.ofBijective _ (hB N.obj N.property)).trans (κ.symm.homToEquiv)).trans
      ((adj.homEquiv _ _).symm.trans ((α.app (op N)).homFromEquiv))).bijective
  let e (N : P.FullSubcategory) : (K ⟶ N.obj) ≃ (M ⟶ G.obj N.obj) :=
    (Equiv.ofBijective _ (ht N)).trans (Equiv.ofBijective _ (hA N.obj N.property)).symm
  have he : ∀ N φ, DA.map (e N φ).op = t N φ := fun N φ =>
    (Equiv.ofBijective _ (hA N.obj N.property)).apply_symm_apply (t N φ)
  have hnat : ∀ (N N' : P.FullSubcategory) (φ : K ⟶ N.obj) (ψ : N ⟶ N'),
      e N' (φ ≫ ψ.hom) = e N φ ≫ G.map ψ.hom := fun N N' φ ψ => by
    refine (hA N'.obj N'.property).1 ((he N' _).trans ?_)
    have h : DA.map (G.map ψ.hom).op ≫ α.inv.app (op N) =
        α.inv.app (op N') ≫ L.map (DB.map ψ.hom.op) := α.inv.naturality ψ.op
    calc t N' (φ ≫ ψ.hom)
        = α.inv.app (op N') ≫ L.map (DB.map ψ.hom.op) ≫
            (adj.homEquiv _ _).symm (DB.map φ.op ≫ κ.inv) := by
          rw [← adj.homEquiv_naturality_left_symm, ← Category.assoc, ← DB.map_comp, ← op_comp]
      _ = DA.map (G.map ψ.hom).op ≫ DA.map (e N φ).op := by
          rw [he, ← Category.assoc, ← h, Category.assoc]
          rfl
      _ = DA.map (e N φ ≫ G.map ψ.hom).op := by rw [op_comp, DA.map_comp]
  refine ⟨e ⟨K, hK⟩ (𝟙 K), fun N hN => ?_⟩
  convert (e ⟨N, hN⟩).bijective using 1
  funext φ
  have h := hnat ⟨K, hK⟩ ⟨N, hN⟩ (𝟙 K) (ObjectProperty.homMk φ)
  exact h.symm.trans (congrArg _ (Category.id_comp _))

end SatakeTheory
