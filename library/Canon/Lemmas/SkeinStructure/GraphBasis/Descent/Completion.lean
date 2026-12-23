/-
Modularity of the completion under direct sums of a category with a dominating split family.
-/
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.Modular
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# A split dominating family makes the completion modular

Let `C` be a ribbon linear category whose unit has scalar endomorphisms and let `S` be a finite
family of non-zero objects with scalar endomorphisms, without morphisms between different
members, through which every identity factors up to sums, and with invertible matrix of traces
of double braidings.  Then the completion of `C` under finite direct sums is modular and `S`
lists its simple objects.

## Main results

* `SkeinStructure.GraphBasis.isModular_additiveCompletion`: the statement above.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k} {I : Type*} (S : I → C)

/-- Every morphism between images of objects under the embedding is an image. -/
theorem exists_embedding_map {X Y : C}
    (f : (additiveCompletion.embedding C).obj X ⟶ (additiveCompletion.embedding C).obj Y) :
    ∃ g : X ⟶ Y, f = (additiveCompletion.embedding C).map g :=
  ⟨f PUnit.unit PUnit.unit, Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => rfl⟩

/-- The identity of a family is a combination of morphisms through the images of `S` when the
identities of its members are combinations of morphisms through `S`. -/
theorem id_mem_span_factor
    (hdom : ∀ A : C, 𝟙 A ∈ Submodule.span k
      {f : A ⟶ A | ∃ (i : I) (a : A ⟶ S i) (b : S i ⟶ A), f = a ≫ b})
    (M : Mat_ C.carrier) :
    𝟙 M ∈ Submodule.span k {f : M ⟶ M | ∃ (i : I)
      (a : M ⟶ (Mat_.embedding C.carrier).obj (S i))
      (b : (Mat_.embedding C.carrier).obj (S i) ⟶ M), f = a ≫ b} := by
  classical
  let F := fun i => (Mat_.embedding C.carrier).obj (M.X i)
  let e : M ≅ ⨁ F :=
    Mat_.isoBiproductEmbedding M
  have h : 𝟙 M = ∑ i, (e.hom ≫ biproduct.π F i) ≫ (Mat_.embedding C.carrier).map (𝟙 (M.X i)) ≫
      (biproduct.ι F i ≫ e.inv) := by
    have hterm : ∀ i, (e.hom ≫ biproduct.π F i) ≫
        (Mat_.embedding C.carrier).map (𝟙 (M.X i)) ≫ (biproduct.ι F i ≫ e.inv) =
        e.hom ≫ (biproduct.π F i ≫ biproduct.ι F i) ≫ e.inv := fun i => by
      rw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp]
      simp only [Category.assoc]
    simp only [hterm]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total]
    simp
  rw [h]
  refine Submodule.sum_mem _ fun i _ => ?_
  generalize e.hom ≫ biproduct.π F i = p
  generalize biproduct.ι F i ≫ e.inv = q
  refine Submodule.span_induction (p := fun u _ => p ≫ (Mat_.embedding C.carrier).map u ≫ q ∈
    Submodule.span k _) ?_ ?_ ?_ ?_ (hdom (M.X i))
  · rintro _ ⟨j, a, b, rfl⟩
    refine Submodule.subset_span ⟨j, p ≫ (Mat_.embedding C.carrier).map a,
      (Mat_.embedding C.carrier).map b ≫ q, ?_⟩
    simp
  · rw [Functor.map_zero, zero_comp, comp_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem ha hb
  · intro c a _ ha
    have := Mat_.embedding_linear (C := C.carrier) k
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    exact Submodule.smul_mem _ _ ha

variable [BraidedCategory C] [RightRigidCategory C]

/-- The embedding of `C` into its completion is braided monoidal. -/
@[instance_reducible]
def embeddingCompletionBraided : (additiveCompletion.embedding C).Braided :=
  Mat_.embeddingBraided (C := C.carrier)

attribute [local instance] embeddingCompletionBraided

omit [RightRigidCategory C] in
/-- The embedding of `C` into its completion preserves the twists. -/
theorem preservesTwist_embedding (θ : 𝟭 C ≅ 𝟭 C) :
    PreservesTwist (additiveCompletion.embedding C) θ (additiveTwist θ) := fun X => by
  change (Mat_.embedding C.carrier).map (θ.hom.app X) =
    (Mat_.twist θ).hom.app ((Mat_.embedding C.carrier).obj X)
  rw [Mat_.twist_hom_app]
  ext ⟨⟩ ⟨⟩
  exact (Mat_.mono_apply_self (M := (Mat_.embedding C.carrier).obj X)
    (N := (Mat_.embedding C.carrier).obj X) id (fun _ => θ.hom.app X) PUnit.unit).symm

/-- **A split dominating family makes the completion modular**, with the members of the family
as its simple objects. -/
theorem isModular_additiveCompletion [Fintype I] [DecidableEq I] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (hne : 𝟙 (𝟙_ C) ≠ 0)
    (hunit : ∀ a : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, a = c • 𝟙 _)
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) (hend : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 _)
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdom : ∀ A : C, 𝟙 A ∈ Submodule.span k
      {f : A ⟶ A | ∃ (i : I) (a : A ⟶ S i) (b : S i ⟶ A), f = a ≫ b})
    (hdet : (Matrix.of fun i j => endScalar k (sPairing θ (S i) (S j))).det ≠ 0) :
    IsModular k (additiveTwist θ) ∧ ∃ e : I ≃ SimpleClass (additiveCompletion C),
      ∀ i, Nonempty ((e i).out ≅ (additiveCompletion.embedding C).obj (S i)) := by
  let E := additiveCompletion.embedding C
  let _ : E.Braided := embeddingCompletionBraided
  have : E.Additive := inferInstanceAs (Mat_.embedding C.carrier).Additive
  have : E.Linear k := Mat_.embedding_linear (C := C.carrier) k
  have : E.Faithful := inferInstanceAs (Mat_.embedding C.carrier).Faithful
  have hend' : ∀ i (f : E.obj (S i) ⟶ E.obj (S i)), ∃ c : k, f = c • 𝟙 _ := fun i f => by
    obtain ⟨g, rfl⟩ := exists_embedding_map f
    obtain ⟨c, rfl⟩ := hend i g
    exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩
  have horth' : ∀ i j, i ≠ j → ∀ f : E.obj (S i) ⟶ E.obj (S j), f = 0 := fun i j hij f => by
    obtain ⟨g, rfl⟩ := exists_embedding_map f
    rw [horth i j hij g]
    exact Functor.map_zero _ _ _
  have o : HomOrthogonal fun i => E.obj (S i) := fun i j hij =>
    ⟨fun f g => by rw [horth' i j hij f, horth' i j hij g]⟩
  have h0' : ∀ i, 𝟙 (E.obj (S i)) ≠ 0 := fun i h => h0 i (E.map_injective (by
    rw [CategoryTheory.Functor.map_id, Functor.map_zero, h]))
  have hdec : ∀ M : additiveCompletion C,
      Nonempty (Semisimple.Decomposition (fun i => E.obj (S i)) M) := fun M => by
    have hspan : 𝟙 M ∈ Submodule.span k {f : M ⟶ M |
        ∃ (i : I) (a : M ⟶ E.obj (S i)) (b : E.obj (S i) ⟶ M), f = a ≫ b} :=
      id_mem_span_factor S hdom M
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hspan
    choose j a b hab using fun t => (g t).2
    refine Semisimple.Decomposition.nonempty_of_sum_comp_eq_id o hend' j
      (fun t => c t • a t) b ?_
    rw [← hg]
    exact Finset.sum_congr rfl fun t _ => by rw [Linear.smul_comp, ← hab t]
  obtain ⟨-, hsimple, hinj, hsurj⟩ :=
    Semisimple.isSemisimple_of_forall_decomposition o hend' h0' hdec
  have hF : IsFusion k (additiveCompletion C) := by
    refine SemisimpleAbelian.isFusion_of_split_family k (fun i => E.obj (S i)) hend' horth'
      (fun M => ?_) ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩ inferInstance
      inferInstance ⟨?_, ?_⟩
    · obtain ⟨D⟩ := hdec M
      obtain ⟨b, hb, hbil⟩ := D.exists_bicone
      exact ⟨D.n, D.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩
    · intro a b hab
      refine TensorCat.smul_id_injective k (X := 𝟙_ (additiveCompletion C)) ?_ hab
      intro h
      exact hne (E.map_injective (by
        rw [CategoryTheory.Functor.map_id, Functor.map_zero]
        exact h))
    · intro f
      obtain ⟨g, hg⟩ := exists_embedding_map (X := 𝟙_ C) (Y := 𝟙_ C) f
      obtain ⟨c, rfl⟩ := hunit g
      refine ⟨c, ?_⟩
      rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hg
      exact hg.symm
  let f : I → SimpleClass (additiveCompletion C) := fun i =>
    @SimpleClass.mk _ _ _ (E.obj (S i)) (hsimple i)
  have hf : ∀ i, Nonempty ((f i).out ≅ E.obj (S i)) := fun i =>
    @SimpleClass.nonempty_out_mk_iso _ _ _ (E.obj (S i)) (hsimple i)
  let e : I ≃ SimpleClass (additiveCompletion C) := Equiv.ofBijective f ⟨fun i j h => hinj i j (by
    obtain ⟨a⟩ := hf i
    obtain ⟨b⟩ := hf j
    exact ⟨a.symm ≪≫ eqToIso (by rw [h]) ≪≫ b⟩), fun a => by
    obtain ⟨i, ⟨u⟩⟩ := hsurj a.out inferInstance
    have := hsimple i
    exact ⟨i, ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨u.symm⟩).trans (SimpleClass.mk_out a)⟩⟩
  refine ⟨⟨⟨hF, isRibbon_additiveTwist hθ⟩, Finite.of_equiv I e, ?_⟩, e, hf⟩
  have : Fintype (SimpleClass (additiveCompletion C)) := Fintype.ofEquiv I e
  classical
  refine Matrix.nondegenerate_of_det_ne_zero (fun h => hdet ?_)
  rw [← h, ← Matrix.det_submatrix_equiv_self e]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  obtain ⟨a⟩ := hf i
  obtain ⟨b⟩ := hf j
  exact ((congrArg (endScalar k) (sPairing_congr (additiveTwist θ) a b)).trans
    (endScalar_sPairing_map k E (preservesTwist_embedding θ) (S i) (S j))).symm

end SkeinStructure.GraphBasis

end
