import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.RefinedNotions.StrongArrows.Proofs.Rex
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompleteDirections
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompletionSpan

/-!
# The 3-category of algebras in strong arrows

The symmetric monoidal 3-category of algebras and strong morphisms in the finitely cocomplete linear
categories can be formed in two ways. Take the algebras in the categories of strong arrows, complete
them in the direction of the bimodules, and then take the underlying 3-fold Segal spaces; or take
the chains of strong morphisms between algebras, their underlying 3-fold Segal spaces, and then the
completion. The results are equivalent.

## Main results

* `RefinedNotions.isNUpleSegal_of_isAlgArrowsEmbedding`: the algebras in the categories of strong
  arrows form 3-uple Segal spaces, so they have a completion in the first direction.
* `RefinedNotions.exists_span_of_isAlgStrongRex`: the equivalence.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open HigherCat.NUpleSimplicialSpace ComparisonTheorems.TCPresentation
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace RefinedNotions

/-- The algebras in the categories of strong arrows form Kan complexes. -/
theorem kanComplex_of_isAlgArrowsEmbedding {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
    (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
        IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {κ : Z ⟶ arrowsAmbient π n}
    (hκ : IsAlgArrowsEmbedding π κ) (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((Z.obj k).obj K) := by
  obtain ⟨hm, hr⟩ := hκ k K.unop
  let q := (arrowsProj π).app (op ((arrowIndex n m).obj K.unop))
  let I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K.unop)
  have : Quasicategory (compositeAlg (deltaPower.proj q n k) I : SSet.{u}) :=
    rowAlg_constRows q n 0 k I (zeroIndex 0) ▸ quasicategory_rowAlg (π := constRows 0 q)
      (fun _ => isSymmetricMonoidal_strongProj hπ hdeg _) k I (zeroIndex 0)
  have := InfinityCat.kanComplex_core (compositeAlg (deltaPower.proj q n k) I : SSet.{u})
  have : Mono ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι) := mono_ihom_map _ _
  have := mono_comp (core (compositeAlg (deltaPower.proj q n k) I : SSet.{u})).ι
    ((compositeAlg (deltaPower.proj q n k) I).ι ≫
      (ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)
  obtain ⟨e, -⟩ := @InfinityCat.exists_iso_comp_eq_of_range_eq _ _ _ _ _ hm this hr
  exact Canon.kanComplex_of_iso e.symm

variable {k : Type w} [CommRing k] {Z D Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {κ : Z ⟶ arrowsAmbient (rexProj k) 1} (hκ : IsAlgArrowsEmbedding (rexProj k) κ)

include hκ

/-- The algebras in the categories of strong arrows of `Rex_k` form Kan complexes. -/
theorem kanComplex_of_isAlgArrowsEmbedding_rexProj (m : SegalGamma)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((Z.obj m).obj K) :=
  kanComplex_of_isAlgArrowsEmbedding (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) hκ m K

/-- The algebras in the categories of strong arrows of `Rex_k` form 3-uple Segal spaces. -/
theorem isNUpleSegal_of_isAlgArrowsEmbedding (m : SegalGamma) : IsNUpleSegal (Z.obj m) := by
  obtain ⟨Y, ι, hι⟩ := exists_isAlgRowsEmbedding k
  obtain ⟨φ, hφ⟩ := exists_levelwise hκ hι
  exact (isNUpleSegal_iff_of_levelwise _ (kanComplex_of_isAlgArrowsEmbedding_rexProj hκ m)
    (kanComplex_of_isAlgRowsEmbedding hι m) (hφ m)).2 (isNUpleSegal_of_isAlgRowsEmbedding hι m)

/-- **The 3-category of algebras and strong morphisms in `Rex_k` from the categories of strong
arrows.** -/
theorem exists_span_of_isAlgStrongRex {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
    {i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B} (h : IsAlgStrongRex k ι i) {δ : Z ⟶ D}
    (hδ : IsFirstCompletion δ) :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)) (q : P ⟶ B)
      (q' : P ⟶ D ⋙ underlyingSegal (1 + 1 + 1)),
        (∀ m K, HigherCat.IsWeakEquivalence ((q.app m).app K)) ∧
          ∀ m K, HigherCat.IsWeakEquivalence ((q'.app m).app K) := by
  obtain ⟨φ, hφ⟩ := exists_levelwise hκ h.1
  obtain ⟨P, -, q, q', -, -, hq, hq'⟩ := exists_span_underlyingSegal
    (kanComplex_of_isAlgArrowsEmbedding_rexProj hκ) hφ (isNUpleSegal_of_isAlgRowsEmbedding h.1)
    (satisfiesCSS_succ_of_isAlgRowsEmbedding h.1) h.2 hδ
  exact ⟨P, q, q', hq, hq'⟩

end RefinedNotions
