import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.DenseIso
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Reindex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Reindex
import Canon.Lemmas.StatementNotions.Supercohomology.Enlargement

/-!
# Restrictions of completed relative tensor products

The completed product of the restriction of a linear Gray category with a constant one is isomorphic
to the restriction of the completed product.

## Main definitions

* `restrictEnlarged b c hV T`: the isomorphism.

## Main results

* `toEnlarged_restrictEnlarged`: it respects the inclusions `x ↦ (x, 1)`.
* `restrictEnlarged_naturality`: it is natural.
* `restrictEnlarged_id`, `restrictEnlarged_comp`: it is the identity for an identity, and compatible
  with composition.
-/

universe u v

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct
open GrayCategories (Summand)

section

variable {k : Type u} [Field k] {ι κ μ : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

theorem IsAdditivelyDense.reindex (c : κ → ι) {D D' : LinearGrayCat.{u, u} k ι} {Φ : D ⟶ D'}
    (hΦ : IsAdditivelyDense Φ) : IsAdditivelyDense ((LinearGrayCat.reindexFunctor c).map Φ) where
  exists_sum h := hΦ.exists_sum h
  generates i j := hΦ.generates (c i) (c j)

variable {X Y Z : CentralCat.{u, u} k ι E} (c : κ → ι) (d : μ → κ)

theorem reindexHom_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) :
    CentralCat.reindexHom c (Φ ≫ Ψ) = CentralCat.reindexHom c Φ ≫ CentralCat.reindexHom c Ψ := rfl

theorem reindex_id (X : CentralCat.{u, u} k ι E) : X.reindex id = X := rfl

theorem reindexHom_id (Φ : X ⟶ Y) : CentralCat.reindexHom id Φ ≍ Φ := HEq.rfl

theorem reindex_reindex (X : CentralCat.{u, u} k ι E) :
    X.reindex (c ∘ d) = (X.reindex c).reindex d := rfl

theorem reindexHom_reindexHom (Φ : X ⟶ Y) : CentralCat.reindexHom (c ∘ d) Φ ≍
    CentralCat.reindexHom d (CentralCat.reindexHom c Φ) := HEq.rfl

end

variable {k : Type u} [Field k] [IsAlgClosed k] {ι κ ω : Type} [Subsingleton ω] (b : ι → ω)
  (c : κ → ι) {V : CentralCat.{u, u} k ω (SuperVec k).1} (hV : IsCompletedDelooping V)
  (T : CentralCat.{u, u} k ι (SuperVec k).1)

variable (V) in
/-- The completed product of a restriction is the restriction of the completed product, as a linear
Gray category. -/
noncomputable def restrictFunctor : ((enlarged (V.reindex (b ∘ c))).obj (T.reindex c)).toGrayCat ≅
    (((enlarged (V.reindex b)).obj T).reindex c).toGrayCat :=
  Summand.functor.mapIso (reindexProduct c T (restricted (𝟭 _) (V.reindex b))) ≪≫
    (Summand.reindex k c).app _

theorem toEnlarged_restrictFunctor :
    (CentralCat.reindexHom c ((toEnlarged b V).app T)).functor =
      ((toEnlarged (b ∘ c) V).app (T.reindex c)).functor ≫ (restrictFunctor b c V T).hom :=
  (Summand.comp_reindex c (reindexProduct c T (restricted (𝟭 _) (V.reindex b)))
    (firstFactor_comp_reindexProduct c T b (restricted (𝟭 _) V))).symm

include hV in
theorem isAdditivelyDense_toEnlarged : IsAdditivelyDense ((toEnlarged b V).app T).functor :=
  (isDenseEmbedding_toEnlarged b hV T).isAdditivelyDense

/-- The completed product of a restriction is the restriction of the completed product. -/
noncomputable def restrictEnlarged : (enlarged (V.reindex (b ∘ c))).obj (T.reindex c) ≅
    ((enlarged (V.reindex b)).obj T).reindex c :=
  isoOfDense (η := (toEnlarged (b ∘ c) V).app (T.reindex c))
    (isAdditivelyDense_toEnlarged _ hV _) ((isAdditivelyDense_toEnlarged b hV T).reindex c)
    (restrictFunctor b c V T) (toEnlarged_restrictFunctor b c T)

theorem toEnlarged_restrictEnlarged :
    (toEnlarged (b ∘ c) V).app (T.reindex c) ≫ (restrictEnlarged b c hV T).hom =
      CentralCat.reindexHom c ((toEnlarged b V).app T) :=
  comp_factorHom (isAdditivelyDense_toEnlarged _ hV _) _

theorem restrictEnlarged_naturality {T T' : CentralCat.{u, u} k ι (SuperVec k).1} (Φ : T ⟶ T') :
    (enlarged (V.reindex (b ∘ c))).map (CentralCat.reindexHom c Φ) ≫
        (restrictEnlarged b c hV T').hom =
      (restrictEnlarged b c hV T).hom ≫
        CentralCat.reindexHom c ((enlarged (V.reindex b)).map Φ) := by
  refine hom_ext_of_comp (η := (toEnlarged (b ∘ c) V).app (T.reindex c)) ?_ ?_
  · exact Summand.reindex_naturality c (R := reindexProduct c T _) (S := reindexProduct c T' _)
      (mapProduct_comp_reindexProduct c (overIdentity Φ)
        (spread (𝟭 (SuperVec k).1).leftUnitor.symm (𝟙 (V.reindex b))) rfl rfl)
  · have e := (toEnlarged (b ∘ c) V).naturality (CentralCat.reindexHom c Φ)
    have e' := congrArg (CentralCat.reindexHom c) ((toEnlarged b V).naturality Φ)
    simp only [Functor.id_map] at e e'
    rw [← Category.assoc, ← e, Category.assoc, toEnlarged_restrictEnlarged, ← reindexHom_comp, e',
      reindexHom_comp, ← toEnlarged_restrictEnlarged b c hV T, Category.assoc]

theorem restrictEnlarged_id :
    (restrictEnlarged b id hV T).hom ≍ 𝟙 ((enlarged (V.reindex b)).obj T) := by
  have hT := reindex_id T
  refine hom_heq (η := (toEnlarged (b ∘ id) V).app (T.reindex id)) (η₁ := (toEnlarged b V).app T)
    hT (congrArg (enlarged (V.reindex b)).obj hT) (reindex_id _) ?_ ?_ ?_
  · exact congr_arg_heq (toEnlarged b V).app hT
  · exact Summand.reindex_map_id (relativeProduct_reindex_id T _) (R := reindexProduct id T _)
      (reindexProduct_id T _)
  · exact (heq_of_eq (toEnlarged_restrictEnlarged b id hV T)).trans ((reindexHom_id _).trans
      (heq_of_eq (Category.comp_id _).symm))

theorem restrictEnlarged_comp {μ : Type} (d : μ → κ) : (restrictEnlarged b (c ∘ d) hV T).hom ≍
    (restrictEnlarged (b ∘ c) d hV (T.reindex c)).hom ≫
      CentralCat.reindexHom d (restrictEnlarged b c hV T).hom := by
  have hT := reindex_reindex c d T
  refine hom_heq (η := (toEnlarged (b ∘ c ∘ d) V).app (T.reindex (c ∘ d)))
    (η₁ := (toEnlarged ((b ∘ c) ∘ d) V).app ((T.reindex c).reindex d)) hT
    (congrArg (enlarged (V.reindex (b ∘ c ∘ d))).obj hT) (reindex_reindex c d _) ?_ ?_ ?_
  · exact congr_arg_heq (toEnlarged (b ∘ c ∘ d) V).app hT
  · exact Summand.reindex_map_comp c d (relativeProduct_reindex_reindex c T _ d)
      (R := reindexProduct c T _) (R' := reindexProduct (c ∘ d) T _)
      (S := reindexProduct d (T.reindex c) _) (reindexProduct_comp c T _ d)
  · refine (heq_of_eq (toEnlarged_restrictEnlarged b (c ∘ d) hV T)).trans
      ((reindexHom_reindexHom c d _).trans (heq_of_eq ?_))
    rw [← toEnlarged_restrictEnlarged b c hV T, reindexHom_comp,
      ← toEnlarged_restrictEnlarged (b ∘ c) d hV (T.reindex c), Category.assoc]

end FurtherProofs.MultifusionClassification
