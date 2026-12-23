import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct
import Canon.Lemmas.HigherFusion.Condensation.UnderlyingSegalComplete
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompletedRows

/-!
# The underlying fold Segal space of completed rows

The underlying (n+2)-fold Segal space of an (n+2)-uple Segal space `X` whose later directions are
complete may be taken before or after completing: if a map `X ⟶ Z` completes every row of the first
direction for itself, the map of underlying (n+2)-fold Segal spaces is a completion.

The rows of `X` and of its underlying fold Segal space differ in the objects only, and a fully
faithful map does not see these: it makes the arrows of `X` the homotopy pullback of those of `Z`,
and this stays true for the restricted objects.

## Main results

* `RefinedNotions.isCompletion_underlyingSegal_map`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

namespace RefinedNotions

variable {n : ℕ}

/-- The underlying n-fold Segal spaces of the columns keep fully faithful maps of rows. -/
theorem isFullyFaithful_whiskerRight_underlyingSegal
    {S T : SimplicialObject (NUpleSimplicialSpace.{u} n)} {σ : S ⟶ T}
    (kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K)) (kT : ∀ a K, SSet.KanComplex ((T.obj a).obj K))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (κ : (Fin n → SimplexCategory)ᵒᵖ) :
    IsFullyFaithful (Functor.whiskerRight (Functor.whiskerRight σ (underlyingSegal n))
      ((evaluation _ _).obj κ)) := by
  have := kS
  have := kT
  have key := Bridge.preservesHomotopyCartesian_underlyingSegal n (ends_comp σ).symm (kS _) (kT _)
    (fun k => kanComplex_tensor _ _) (fun k => kanComplex_tensor _ _) h κ
  have i (A : NUpleSimplicialSpace.{u} n) :
      IsWeakEquivalence (lift (((underlyingSegal n).map (fst A A)).app κ)
        (((underlyingSegal n).map (snd A A)).app κ)) :=
    have := isIso_lift_underlyingSegal_map_fst_snd_app n A A κ
    isWeakEquivalence_of_isIso _
  have hm {A B C : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) (g : B ⟶ C) :
      ((underlyingSegal n).map f).app κ ≫ ((underlyingSegal n).map g).app κ =
        ((underlyingSegal n).map (f ≫ g)).app κ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp]
  have he (R : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
      ((underlyingSegal n).map (ends R)).app κ ≫
        lift (((underlyingSegal n).map (fst _ _)).app κ)
          (((underlyingSegal n).map (snd _ _)).app κ) =
            ends ((R ⋙ underlyingSegal n) ⋙ (evaluation _ _).obj κ) := by
    ext : 1
    · rw [Category.assoc, lift_fst, hm, lift_fst]
      exact (lift_fst _ _).symm
    · rw [Category.assoc, lift_snd, hm, lift_snd]
      exact (lift_snd _ _).symm
  have hg {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) :
      ((underlyingSegal n).map (f ⊗ₘ f)).app κ ≫ lift (((underlyingSegal n).map (fst B B)).app κ)
        (((underlyingSegal n).map (snd B B)).app κ) =
          lift (((underlyingSegal n).map (fst A A)).app κ)
            (((underlyingSegal n).map (snd A A)).app κ) ≫
              (((underlyingSegal n).map f).app κ ⊗ₘ ((underlyingSegal n).map f).app κ) := by
    ext : 1
    · rw [Category.assoc, lift_fst, hm, tensorHom_fst, Category.assoc, tensorHom_fst,
        lift_fst_assoc, hm]
    · rw [Category.assoc, lift_snd, hm, tensorHom_snd, Category.assoc, tensorHom_snd,
        lift_snd_assoc, hm]
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (i _) (i _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((he S).trans (Category.id_comp _).symm) ((he T).trans (Category.id_comp _).symm) (hg _) key.w
    (ends_comp (Functor.whiskerRight (Functor.whiskerRight σ (underlyingSegal n))
      ((evaluation _ _).obj κ))).symm).1 key

/-- The restriction of the objects has the same first row, up to weak homotopy equivalence, and so
have the underlying n-fold Segal spaces of its columns. -/
theorem isWeakEquivalence_underlyingSegalCounit_restrictObjectsι
    {S : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K)) (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence
      (((Functor.whiskerLeft ((restrictObjects n).obj S) (underlyingSegalCounit n) ≫
        (restrictObjectsι n).app S).app a).app (op (zeroIndex n))) := by
  refine (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex n _
    (kanComplex_restrictObjects_obj_obj S kS a)).comp
      (isWeakEquivalence_restrictObjectsι_app_app_app S kS _ _ ?_)
  rw [toZero_zeroIndex]
  exact isWeakEquivalence_of_isIso _

/-- Functorial completions of n-fold Segal spaces, for `n ≥ 1`. -/
theorem exists_functor_isCompletion (n : ℕ) :
    ∃ (L : NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (n + 1)) (η : 𝟭 _ ⟶ L),
      ∀ X, IsNFoldSegal X → IsCompletion (η.app X) := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} (n + 1)
  exact ⟨L, η, fun X hX =>
    have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (Bridge.canon_isNFoldSegalSpace hX fun K => hX.1.kanComplex_obj 0 K.unop) (hL X).1 (hL X).2
    ⟨hX, Bridge.isCompleteNFoldSegal_of_canon h.isComplete,
      isDwyerKanEquivalence_of_universal h⟩⟩

/-- Complete every row of a simplicial object in n-uple simplicial spaces for itself. The underlying
n-fold Segal spaces of the columns, with restricted objects, are then completed too, if they form an
(n+1)-fold Segal space and the column of arrows is complete. -/
theorem isCompletion_joinFirst_map_restrictObjects_map
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X))
    {S T : SimplicialObject (NUpleSimplicialSpace.{u} n)} {σ : S ⟶ T}
    (hS : IsNFoldSegal ((joinFirst n).obj ((restrictObjects n).obj S ⋙ underlyingSegal n)))
    (kS : ∀ a K, SSet.KanComplex ((S.obj a).obj K))
    (hc : IsCompleteNFoldSegal ((underlyingSegal n).obj (((restrictObjects n).obj S).obj (op ⦋1⦌))))
    (h : ∀ κ, IsCompletion (ofSimplicial.map (Functor.whiskerRight σ ((evaluation _ _).obj κ)))) :
    IsCompletion ((joinFirst n).map
      (Functor.whiskerRight ((restrictObjects n).map σ) (underlyingSegal n))) := by
  have h := fun κ => (isCompletion_ofSimplicial_map_iff _).1 (h κ)
  have kT : ∀ a K, SSet.KanComplex ((T.obj a).obj K) := fun a K => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (h K).2.1.1.1 m
  have kP := kanComplex_restrictObjects_obj_obj S kS
  have kQ := kanComplex_restrictObjects_obj_obj T kT
  have hW := isSegalSpace_comp_underlyingSegal_comp_evaluation n ((restrictObjects n).obj T)
    fun κ => isSegalSpace_restrictObjects_comp_evaluation T κ (kT _ _) (h (op κ)).2.1.1
  let ε (R : SimplicialObject (NUpleSimplicialSpace.{u} n)) :=
    Functor.whiskerLeft ((restrictObjects n).obj R) (underlyingSegalCounit n) ≫
      (restrictObjectsι n).app R
  have w (R : SimplicialObject (NUpleSimplicialSpace.{u} n))
      (kR : ∀ a K, SSet.KanComplex ((R.obj a).obj K)) (a : SimplexCategoryᵒᵖ) :
      IsWeakEquivalence (((ε R).app a).app (op (zeroIndex n))) :=
    isWeakEquivalence_underlyingSegalCounit_restrictObjectsι kR a
  refine isCompletion_joinFirst_map hη hS hc hW (isEssentiallyConstant_underlyingSegal _ _ (kQ _)
    (isEssentiallyConstant_restrictObjects_obj_zero T)) ?_
      (isFullyFaithful_whiskerRight_underlyingSegal kP kQ fun κ =>
        isFullyFaithful_restrictObjects_map kS kT (h κ).2.2.1) ?_
  · exact (isCompleteSegalSpace_iff_of_levelwise
      (Functor.whiskerRight (ε T) ((evaluation _ _).obj _))
      (hW _).1 (fun _ => kT _ _) fun m => w T kT (op ⦋m⦌)).2 (h _).2.1
  · have e : Functor.whiskerRight ((restrictObjects n).map σ) (underlyingSegal n) ≫ ε T =
        ε S ≫ σ := by
      refine NatTrans.ext (funext fun a => ?_)
      simp only [ε, Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app,
        NatTrans.naturality_assoc, Category.assoc]
      exact congrArg ((underlyingSegalCounit n).app _ ≫ ·)
        (NatTrans.congr_app ((restrictObjectsι n).naturality σ) a)
    exact surjective_mapπ₀_of_comp_eq (NatTrans.congr_app (NatTrans.congr_app e _) _)
      (w T kT _).bijective_mapπ₀.1 (w S kS _).bijective_mapπ₀.2 (h _).2.2.2

/-- **Completion and the underlying fold Segal space.** Let the later directions of an (n+2)-uple
Segal space be complete, and complete each of its rows, a Segal space, for itself. The underlying
(n+2)-fold Segal space of the result is a completion of the underlying (n+2)-fold Segal space. -/
theorem isCompletion_underlyingSegal_map {X Z : NUpleSimplicialSpace.{u} (n + 1 + 1)} {c : X ⟶ Z}
    (hX : IsNUpleSegal X) (hc : ∀ i : Fin (n + 1), SatisfiesCSS X i.succ)
    (h : ∀ κ, IsCompletion
      (ofSimplicial.map (Functor.whiskerRight (curryMap c) ((evaluation _ _).obj κ)))) :
    IsCompletion ((underlyingSegal (n + 1 + 1)).map c) := by
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.kanComplex_obj 0 K.unop
  have hU := isNFoldSegal_underlyingSegal _ X kX hX
  have kS : ∀ a K, SSet.KanComplex ((((splitFirst (n + 1)).obj X).obj a).obj K) :=
    fun a k => kX (op ((consFunctor (n + 1)).obj (a.unop, k.unop)))
  obtain ⟨L, η, hη⟩ := exists_functor_isCompletion.{u} n
  have hcol : ∀ (a : SimplexCategory) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
      IsSegalSpace ((((splitFirst (n + 1)).obj X).obj (op a)).slice i κ) := fun a i κ => by
    have h := hX i.succ ((consAt (n + 1) a).obj κ)
    rw [← NUpleSimplicialSpace.slice_curry_obj] at h
    exact h
  rw [underlyingSegal_succ_succ] at hU ⊢
  refine isCompletion_joinFirst_map_restrictObjects_map hη hU kS
    (HigherFusion.Condensation.isCompleteNFoldSegal_underlyingSegal (n + 1) _
      (kanComplex_restrictObjects_obj_obj _ kS _)
      (fun i κ => isSegalSpace_slice_restrictObjects_obj _ _ i κ (kS _ _) (hcol _ _ _) (hcol _ _ _))
      fun i κ => isCompleteSegalSpace_slice_restrictObjects_obj _ _ i _ (kS _ _)
        (HigherFusion.Condensation.satisfiesCSS_splitFirst_obj X i (hc i) _ κ)
        (HigherFusion.Condensation.satisfiesCSS_splitFirst_obj X i (hc i) _ κ)) h

end RefinedNotions
