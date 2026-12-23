import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.UniverseDescent
import Canon.Lemmas.HigherCat.Proofs.CompletionCospan
import Canon.Lemmas.TensorCat.TC.Proofs.LabelCompletions
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels

/-!
# The labels of the 3-category of finite tensor categories are unique

Two presentations of the 3-category of finite tensor categories by its own objects and 1-morphisms
are equivalent, by equivalences that keep these.

## Main result

* `TensorCat.TCPresentation.exists_span`: **the 3-category is unique, with its labels**.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open HigherCat.NUpleSimplicialSpace (objMap curryMap)
open Supplements (exists_writesStrings)
open TensorCat.TCPresentation (homSpaceArrow)

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {Y T T' U : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ T}
  {j' : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ T'}
  {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T}
  {a' : A' ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T'}
  {f : T ⟶ U} {g : T' ⟶ U}

/-- Cells with one algebra go to one component of a diagram that receives the two completions by
which they are described. -/
theorem HasAlgebra.π₀_mk_eq (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hfg : ∀ m K x, SSet.mapπ₀ (((j ≫ f).app m).app K) x = SSet.mapπ₀ (((j' ≫ g).app m).app K) x)
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (hK : IsStringLevel K) {J : Fin 1 → SimplexCategory}
    {α : RexAlgebra.{w} k J} {c : SSet.π₀ ((Y.obj (1 : ℕ)).obj K)}
    (hα : ∀ y : ((Y.obj (1 : ℕ)).obj K) _⦋0⦌, IsEquivalentToAlgebra ι y α ↔ SSet.π₀.mk y = c)
    {x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌} {x' : ((A'.obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : HasAlgebra ι j a x α) (h' : HasAlgebra ι j' a' x' α) :
    SSet.π₀.mk ((((a ≫ f).app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up x)) =
      SSet.π₀.mk ((((a' ≫ g).app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up x')) := by
  obtain ⟨z, hz, hx⟩ := h
  obtain ⟨z', hz', hx'⟩ := h'
  have e : SSet.π₀.mk z = SSet.π₀.mk z' := by
    refine (isWeakEquivalence_underlyingSegalCounit_app_strings _
      (kanComplex_tensorPart hι (1 : ℕ)) K hK).bijective_mapπ₀.1 ?_
    exact (SSet.mapπ₀_mk _ _).trans ((π₀_mk_eq_of_tensorPart hι
      (((hα _).1 hz).trans ((hα _).1 hz').symm)).trans (SSet.mapπ₀_mk _ _).symm)
  have h₁ := congrArg (SSet.mapπ₀ ((f.app (1 : ℕ)).app K)) hx
  have h₂ := congrArg (SSet.mapπ₀ ((g.app (1 : ℕ)).app K)) hx'
  exact h₁.trans ((hfg (1 : ℕ) K (SSet.π₀.mk z)).trans
    ((congrArg (SSet.mapπ₀ (((j' ≫ g).app (1 : ℕ)).app K)) e).trans h₂.symm))

end ComparisonTheorems.TCPresentation

namespace TensorCat.TCPresentation

open ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- **The 3-category of finite tensor categories is unique, with its labels.** Let `P` and `P'` be
presentations by its own objects and 1-morphisms.  They are the ends of a span of levelwise weak
homotopy equivalences, out of a functor with such a presentation, that keep the object of every
finite tensor category and the 1-morphism of every finite bimodule category, up to equivalence. -/
theorem exists_span {P : TensorCat.TCPresentation k A} {P' : TensorCat.TCPresentation k A'}
    (h : IsLabelledTC A P.obj fun M => objMap (homSpaceArrow _ (P.obj _) (P.obj _)) (P.one M))
    (h' : IsLabelledTC A' P'.obj fun M =>
      objMap (homSpaceArrow _ (P'.obj _) (P'.obj _)) (P'.one M)) :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (Q : TensorCat.TCPresentation k E) (a : E ⟶ A)
      (b : E ⟶ A'),
      IsLabelledTC E Q.obj (fun M => objMap (homSpaceArrow _ (Q.obj _) (Q.obj _)) (Q.one M)) ∧
      (∀ m K, IsWeakEquivalence ((a.app m).app K) ∧ IsWeakEquivalence ((b.app m).app K)) ∧
        (∀ C, IsEquivalentObj (A.obj (1 : ℕ)) (objMap (a.app (1 : ℕ)) (Q.obj C)) (P.obj C) ∧
          IsEquivalentObj (A'.obj (1 : ℕ)) (objMap (b.app (1 : ℕ)) (Q.obj C)) (P'.obj C)) ∧
        ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
          IsEquivalentObj ((A.obj (1 : ℕ)).curry _⦋1⦌)
            (objMap ((curryMap (a.app (1 : ℕ))).app (op ⦋1⦌))
              (objMap (homSpaceArrow _ (Q.obj C) (Q.obj D)) (Q.one M)))
            (objMap (homSpaceArrow _ (P.obj C) (P.obj D)) (P.one M)) ∧
          IsEquivalentObj ((A'.obj (1 : ℕ)).curry _⦋1⦌)
            (objMap ((curryMap (b.app (1 : ℕ))).app (op ⦋1⦌))
              (objMap (homSpaceArrow _ (Q.obj C) (Q.obj D)) (Q.one M)))
            (objMap (homSpaceArrow _ (P'.obj C) (P'.obj D)) (P'.one M)) := by
  obtain ⟨kA, Y, B, T, ι, i, j, v, a, ⟨hi, hj, hv, ha⟩, hobj, hone⟩ := h
  have hι := hi.1
  obtain ⟨T', j', a', hj', ha', hobj', hone'⟩ := h'.exists_completion hι
  obtain ⟨W, f, g, kW, hf, hg, hfg⟩ := exists_cospan_of_isCompletion j j' hj hj'
  obtain ⟨E, p, q, kE, hp, hq, hpq⟩ := exists_gammaSpan_of_cospan.{w, w + 2} kA h'.1 kW
    (a ≫ f) (a' ≫ g) (fun m K => (ha m K).comp (hf m K)) fun m K => (ha' m K).comp (hg m K)
  have hpa (m K) : IsWeakEquivalence (((Functor.whiskerRight p ((Functor.whiskeringRight _ _ _).obj
      SSet.uliftFunctor.{w + 2, w}) ≫ a).app m).app K) :=
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 2} _).2
        ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hp m K)))).comp (ha m K)
  obtain ⟨Q, hQ, hQ'⟩ := exists_presentation_isMorphismOf hι hj kE hpa
  replace hQ C := (hQ C _).1 (.refl _ _)
  replace hQ' {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) :=
    (hQ' M _).1 (.refl _ _)
  obtain ⟨V, hV⟩ := exists_writesStrings hι
  have key {K : (Fin 3 → SimplexCategory)ᵒᵖ} (hK : IsStringLevel K) {J : Fin 1 → SimplexCategory}
      {α : RexAlgebra.{w} k J} {c : SSet.π₀ ((Y.obj (1 : ℕ)).obj K)}
      (hα : ∀ y : ((Y.obj (1 : ℕ)).obj K) _⦋0⦌, IsEquivalentToAlgebra ι y α ↔ SSet.π₀.mk y = c)
      {e : ((E.obj (1 : ℕ)).obj K) _⦋0⦌} {x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌}
      {x' : ((A'.obj (1 : ℕ)).obj K) _⦋0⦌}
      (he : HasAlgebra ι j (Functor.whiskerRight p _ ≫ a) e α) (h : HasAlgebra ι j a x α)
      (h' : HasAlgebra ι j' a' x' α) :
      SSet.π₀.mk (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e) = SSet.π₀.mk x ∧
        SSet.π₀.mk (((q.app (1 : ℕ)).app K).app (op ⦋0⦌) e) = SSet.π₀.mk x' := by
    have he' : HasAlgebra ι j a (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e) α := he
    have h₁ := he'.π₀_mk_eq hι hfg hK hα h'
    have h₂ := h.π₀_mk_eq hι hfg hK hα h'
    exact ⟨(π₀_mk_up_iff ((ha _ K).comp (hf _ K)) _ _).1 (h₁.trans h₂.symm),
      (π₀_mk_up_iff ((ha' _ K).comp (hg _ K)) _ _).1 ((hpq _ K e).symm.trans h₁)⟩
  refine ⟨E, Q, p, q, ⟨kE, Y, B, T, ι, i, j, v, _, ⟨hi, hj, hv, hpa⟩, hQ, hQ'⟩,
    fun m K => ⟨hp m K, hq m K⟩, fun C => ?_, fun {C D} M => ?_⟩
  · have h := key rfl (isEquivalentToAlgebra_tensorAlgebra_iff hι hV.writesLevels C) (hQ C)
      (hobj C) (hobj' C)
    exact ⟨(isEquivalentObj_iff_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ)) _ _).2 h.1,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (P'.monoidal.2 (1 : ℕ)) _ _).2 h.2⟩
  · have h := key rfl (isEquivalentToAlgebra_bimoduleAlgebra_iff hι hV.writesLevels M) (hQ' M)
      (hone M) (hone' M)
    exact ⟨(isEquivalentObj_iff_of_isCompleteNFoldSegal
        (BraidedDualizability.BrTensModel.isCompleteNFoldSegal_arrows (P.monoidal.2 (1 : ℕ)) _)
          _ _).2 h.1, (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (BraidedDualizability.BrTensModel.isCompleteNFoldSegal_arrows (P'.monoidal.2 (1 : ℕ)) _)
          _ _).2 h.2⟩

end TensorCat.TCPresentation
