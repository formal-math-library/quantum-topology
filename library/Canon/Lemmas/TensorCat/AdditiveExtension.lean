/-
Extensions of braided functors to completions under finite direct sums.
-/
import Canon.Lemmas.TensorCat.BraidedEnvelope
import Canon.TensorCat.AdditiveCompletion

/-!
# Extensions to the completion under finite direct sums

* `TensorCat.exists_additiveExtension_iso`, `TensorCat.exists_additiveExtension`: a faithful
  linear braided functor to a category with finite direct sums that carries one twist to
  another extends to such a functor on the completion under finite direct sums: apply it entry
  by entry and take direct sums.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u u'

namespace TensorCat

/-- If an equivalence carries an automorphism of the identity functor to another, so does its
inverse. -/
theorem inverse_map_natAut {D : Type u} [Category.{v} D] {M : Type u'} [Category.{v} M]
    (e : D ≌ M) (θ : 𝟭 D ≅ 𝟭 D) (Θ : 𝟭 M ≅ 𝟭 M)
    (h : ∀ X : D, e.functor.map (θ.hom.app X) = Θ.hom.app (e.functor.obj X)) (Y : M) :
    e.inverse.map (Θ.hom.app Y) = θ.hom.app (e.inverse.obj Y) := by
  apply e.functor.map_injective
  have hn := Θ.hom.naturality (e.counitIso.hom.app Y)
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hn
  simp only [h, Equivalence.fun_inv_map, Equivalence.counit, Equivalence.counitInv,
    Functor.id_obj, Functor.comp_obj, reassoc_of% hn]
  simp

/-- A faithful linear braided functor to a category with finite direct sums that preserves the
twists extends to one on the completion under finite direct sums, which restricts to the functor
and is full if the functor is. -/
theorem exists_additiveExtension_iso {k : Type w} [Field k] {A : LinearMonoidalCat.{w, v, u} k}
    [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : LinearMonoidalCat.{w, v, u'} k} [BraidedCategory D]
    [HasFiniteBiproducts D] {θ' : 𝟭 D ≅ 𝟭 D} (F : A ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.Faithful] (h : PreservesTwist F θ θ') :
    ∃ (G : additiveCompletion A ⥤ D) (_ : G.Braided), G.Additive ∧ G.Linear k ∧ G.Faithful ∧
      PreservesTwist G (additiveTwist θ) θ' ∧ (F.Full → G.Full) ∧
        ∀ X : A, Nonempty (G.obj ((additiveCompletion.embedding A).obj X) ≅ F.obj X) := by
  have := Mat_.embedding_linear (C := D.carrier) k
  have := isEquivalence_embedding D.carrier
  let e : D.carrier ≌ Mat_ D.carrier := (Mat_.embedding D.carrier).asEquivalence
  let _ : e.functor.Braided := Mat_.embeddingBraided (C := D.carrier)
  have : e.functor.Additive := inferInstanceAs (Mat_.embedding D.carrier).Additive
  have : e.functor.Linear k := Mat_.embedding_linear (C := D.carrier) k
  have : e.inverse.Additive := Equivalence.inverse_additive e
  let _ : e.inverse.Braided := inverseBraided e
  have hF : F.mapMat_.Faithful := ⟨fun {M N} f g hfg => Mat_.hom_ext _ _ fun i j =>
    F.map_injective (congrFun (congrFun hfg i) j)⟩
  refine ⟨F.mapMat_ ⋙ e.inverse, (inferInstance : (F.mapMat_ ⋙ e.inverse).Braided),
    (inferInstance : (F.mapMat_ ⋙ e.inverse).Additive),
    (inferInstance : (F.mapMat_ ⋙ e.inverse).Linear k),
    (inferInstance : (F.mapMat_ ⋙ e.inverse).Faithful), fun M => ?_, fun hfull => ?_,
    fun X => ⟨(e.unitIso.app (F.obj X)).symm⟩⟩
  rotate_left
  · have : F.mapMat_.Full := ⟨fun {M N} g => ⟨fun i j => F.preimage (g i j),
      Mat_.hom_ext _ _ fun i j => F.map_preimage (g i j)⟩⟩
    exact (inferInstance : (F.mapMat_ ⋙ e.inverse).Full)
  have hemb : ∀ X : D.carrier, e.functor.map (θ'.hom.app X) =
      (Mat_.twist θ').hom.app (e.functor.obj X) := fun X => by
    change (Mat_.embedding D.carrier).map (θ'.hom.app X) =
      (Mat_.twist θ').hom.app ((Mat_.embedding D.carrier).obj X)
    rw [Mat_.twist_hom_app]
    ext ⟨⟩ ⟨⟩
    exact (Mat_.mono_apply_self (M := (Mat_.embedding D.carrier).obj X)
      (N := (Mat_.embedding D.carrier).obj X) id (fun _ => θ'.hom.app X) PUnit.unit).symm
  have hM : ∀ N : Mat_ A.carrier, F.mapMat_.map ((Mat_.twist θ).hom.app N) =
      (Mat_.twist θ').hom.app (F.mapMat_.obj N) := fun N => by
    refine (congrArg F.mapMat_.map (Mat_.twist_hom_app θ N)).trans ?_
    refine (Mat_.mapMat_map_mono F (M := N) (N := N) id _).trans ?_
    refine Eq.trans ?_ (Mat_.twist_hom_app θ' (F.mapMat_.obj N)).symm
    exact congrArg (Mat_.mono (M := F.mapMat_.obj N) (N := F.mapMat_.obj N) id)
      (funext fun i => h (N.X i))
  exact (congrArg e.inverse.map (hM M)).trans (inverse_map_natAut e θ' _ hemb _)

/-- A faithful linear braided functor to a category with finite direct sums that preserves the
twists extends to one on the completion under finite direct sums. -/
theorem exists_additiveExtension {k : Type w} [Field k] {A : LinearMonoidalCat.{w, v, u} k}
    [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : LinearMonoidalCat.{w, v, u'} k} [BraidedCategory D]
    [HasFiniteBiproducts D] {θ' : 𝟭 D ≅ 𝟭 D} (F : A ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.Faithful] (h : PreservesTwist F θ θ') :
    ∃ (G : additiveCompletion A ⥤ D) (_ : G.Braided), G.Additive ∧ G.Linear k ∧ G.Faithful ∧
      PreservesTwist G (additiveTwist θ) θ' := by
  obtain ⟨G, hG, h₁, h₂, h₃, h₄, -⟩ := exists_additiveExtension_iso F h
  exact ⟨G, hG, h₁, h₂, h₃, h₄⟩

end TensorCat
