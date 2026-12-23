/-
Extensions and based maps transported along an isomorphism of groups.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.FromData
import Canon.Lemmas.TensorCat.GradedExtension.Reindex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Algebra.Group.Shrink

/-!
# Transport along an isomorphism of groups

* `TensorCat.GradedExtension.quotEquivOfMulEquiv`: extensions up to equivalence by isomorphic
  groups correspond.
* `TensorCat.exists_loop_functor`: the category of a finite group in a larger universe is the
  category `TensorCat.Loop H` for an isomorphic group `H` in a small universe.
* `SSet.exists_quot_basedMaps_equiv`: based maps up to based homotopy are transported along an
  isomorphism of the sources.
-/

noncomputable section

universe w t t' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {B B' X : SSet.{u}}

/-- Based maps up to based homotopy out of isomorphic based simplicial sets correspond, by
composition with the isomorphism. -/
theorem exists_quot_basedMaps_equiv (i : B ≅ B') {b : B _⦋0⦌} {b' : B' _⦋0⦌}
    (hi : i.hom.app _ b = b') (v : X _⦋0⦌) :
    ∃ e : Quot (fun φ ψ : {φ : B ⟶ X // φ.app _ b = v} => ∃ K : B ⊗ Δ[1] ⟶ X,
        ι₀ ≫ K = φ.1 ∧ ι₁ ≫ K = ψ.1 ∧
          (Subcomplex.ofSimplex b).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (Subcomplex.ofSimplex b).ι ≫ φ.1) ≃
      Quot (fun φ ψ : {φ : B' ⟶ X // φ.app _ b' = v} => ∃ K : B' ⊗ Δ[1] ⟶ X,
        ι₀ ≫ K = φ.1 ∧ ι₁ ≫ K = ψ.1 ∧
          (Subcomplex.ofSimplex b').ι ▷ Δ[1] ≫ K =
            fst _ _ ≫ (Subcomplex.ofSimplex b').ι ≫ φ.1),
      ∀ φ ψ, ψ.1 = i.inv ≫ φ.1 → e (Quot.mk _ φ) = Quot.mk _ ψ := by
  have hi' : i.inv.app _ b' = b := by
    rw [← hi, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, i.hom_inv_id]
    rfl
  have key : ∀ {C C' : SSet.{u}} (j : C' ⟶ C) {c : C _⦋0⦌} {c' : C' _⦋0⦌},
      j.app _ c' = c → ∀ (φ ψ : C ⟶ X) (K : C ⊗ Δ[1] ⟶ X), ι₀ ≫ K = φ → ι₁ ≫ K = ψ →
      (Subcomplex.ofSimplex c).ι ▷ Δ[1] ≫ K = fst _ _ ≫ (Subcomplex.ofSimplex c).ι ≫ φ →
        ι₀ ≫ j ▷ Δ[1] ≫ K = j ≫ φ ∧ ι₁ ≫ j ▷ Δ[1] ≫ K = j ≫ ψ ∧
          (Subcomplex.ofSimplex c').ι ▷ Δ[1] ≫ j ▷ Δ[1] ≫ K =
            fst _ _ ≫ (Subcomplex.ofSimplex c').ι ≫ j ≫ φ := by
    intro C C' j c c' hj φ ψ K h₀ h₁ hK
    refine ⟨by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁], ?_⟩
    let m : ((Subcomplex.ofSimplex c' : C'.Subcomplex) : SSet) ⟶ Subcomplex.ofSimplex c :=
      Subcomplex.lift ((Subcomplex.ofSimplex c').ι ≫ j) (by
        rw [Subcomplex.range_comp,
          show Subcomplex.range (Subcomplex.ofSimplex c').ι = Subcomplex.ofSimplex c' from
            Subfunctor.range_ι _, Subcomplex.image_ofSimplex, hj])
    have hm : m ≫ (Subcomplex.ofSimplex c).ι = (Subcomplex.ofSimplex c').ι ≫ j := rfl
    rw [← comp_whiskerRight_assoc, ← hm, comp_whiskerRight_assoc, hK, whiskerRight_fst_assoc,
      reassoc_of% hm]
  refine ⟨{
    toFun := Quot.map (fun φ => ⟨i.inv ≫ φ.1, (congrArg (φ.1.app _) hi').trans φ.2⟩)
      fun φ ψ ⟨K, h₀, h₁, hK⟩ => ⟨_, key i.inv hi' φ.1 ψ.1 K h₀ h₁ hK⟩
    invFun := Quot.map (fun φ => ⟨i.hom ≫ φ.1, (congrArg (φ.1.app _) hi).trans φ.2⟩)
      fun φ ψ ⟨K, h₀, h₁, hK⟩ => ⟨_, key i.hom hi φ.1 ψ.1 K h₀ h₁ hK⟩
    left_inv := ?_, right_inv := ?_ }, fun φ ψ h => congrArg (Quot.mk _) (Subtype.ext h.symm)⟩
  · rintro ⟨φ⟩
    exact congrArg (Quot.mk _) (Subtype.ext (by simp))
  · rintro ⟨φ⟩
    exact congrArg (Quot.mk _) (Subtype.ext (by simp))

end SSet

namespace TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {H : Type t} [Group H]
  {G : Type t'} [Group G]

/-- Reindexing preserves equivalence. -/
theorem IsEquivalent.reindex {E E' : GradedExtension C H} (h : IsEquivalent E E') (e : H ≃* G) :
    IsEquivalent (E.reindex e) (E'.reindex e) := by
  obtain ⟨F, hF, ht, he, hg, α, hα⟩ := h
  let F' : (E.reindex e).total.carrier ⥤ (E'.reindex e).total.carrier := F
  let : F'.Monoidal := hF
  exact ⟨F', inferInstance, ht, he, fun g X hX => hg (e.symm g) X hX, α,
    { unit := hα.unit, tensor := hα.tensor }⟩

/-- Reindexing back gives an equivalent extension. -/
theorem isEquivalent_reindex_reindex_symm (E : GradedExtension C H) (e : H ≃* G) :
    IsEquivalent ((E.reindex e).reindex e.symm) E := by
  let E₂ := (E.reindex e).reindex e.symm
  let D := E₂.total.carrier
  let F : D ⥤ E.total.carrier := 𝟭 E.total.carrier
  let : F.Monoidal := (inferInstance : (𝟭 E.total.carrier).Monoidal)
  have ht : IsTensorFunctor k F :=
    (⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩ :
      IsTensorFunctor k (𝟭 E.total.carrier))
  refine ⟨F, inferInstance, ht, (inferInstance : (𝟭 E.total.carrier).IsEquivalence),
    fun g X hX => ?_, Iso.refl _, ?_⟩
  · have hX' : E.grading.component (e.symm (e.symm.symm g)) X := hX
    rwa [MulEquiv.symm_symm, MulEquiv.symm_apply_apply] at hX'
  · exact { unit := by
              rw [Iso.refl_hom, NatTrans.id_app]
              erw [Category.comp_id]
              change 𝟙 _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.ε E.ι).hom =
                𝟙 _ ≫ (Functor.LaxMonoidal.ε E.ι).hom
              rw [Category.id_comp]
            tensor := fun X Y => by
              simp only [Iso.refl_hom, NatTrans.id_app]
              erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
              change 𝟙 _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.μ E.ι X Y).hom =
                𝟙 _ ≫ (Functor.LaxMonoidal.μ E.ι X Y).hom
              rw [Category.id_comp] }

/-- Extensions up to equivalence by isomorphic groups correspond. -/
def quotEquivOfMulEquiv (e : H ≃* G) :
    Quot (IsEquivalent (C := C) (G := H)) ≃ Quot (IsEquivalent (C := C) (G := G)) where
  toFun := Quot.map (·.reindex e) fun _ _ h => h.reindex e
  invFun := Quot.map (·.reindex e.symm) fun _ _ h => h.reindex e.symm
  left_inv := by
    rintro ⟨E⟩
    exact Quot.sound (E.isEquivalent_reindex_reindex_symm e)
  right_inv := by
    rintro ⟨E⟩
    have := E.isEquivalent_reindex_reindex_symm e.symm
    rw [MulEquiv.symm_symm] at this
    exact Quot.sound this

end GradedExtension

/-- A finite group `G` in the universe of the bimodule categories is isomorphic to a group `H` in
the small universe, and inversion makes the category of `G` isomorphic to the loop category of `H`,
where morphisms compose in the order of multiplication. -/
theorem exists_loop_functor (G : Type (w + 2)) [Group G] [Finite G] :
    ∃ (H : Type w) (_ : Group H) (_ : Finite H) (f : G ≃* H) (F : SingleObj G ⥤ Loop H)
      (F' : Loop H ⥤ SingleObj G), F ⋙ F' = 𝟭 _ ∧ F' ⋙ F = 𝟭 _ ∧
        ∀ {a b : Loop H} (x : a ⟶ b), Loop.degree x = f (F'.map x : G)⁻¹ := by
  let H := Shrink.{w} G
  let f : G ≃* H := Shrink.mulEquiv.symm
  let g : G ≃* ULift.{w + 2} Hᵐᵒᵖ := f.trans ((MulEquiv.inv' _).trans MulEquiv.ulift.symm)
  let F : SingleObj G ⥤ Loop H := SingleObj.mapHom _ _ g.toMonoidHom
  let F' : Loop H ⥤ SingleObj G := SingleObj.mapHom _ _ g.symm.toMonoidHom
  have h₁ : F ⋙ F' = 𝟭 _ := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ x => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.id_map]
    exact g.symm_apply_apply x
  have h₂ : F' ⋙ F = 𝟭 _ := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ x => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.id_map]
    exact g.apply_symm_apply x
  refine ⟨H, inferInstance, Finite.of_equiv _ f.toEquiv, f, F, F', h₁, h₂, fun {_ _} x => ?_⟩
  rw [map_inv]
  exact congrArg (fun y : ULift.{w + 2} Hᵐᵒᵖ => y.down.unop) (g.apply_symm_apply x).symm

end TensorCat

end
