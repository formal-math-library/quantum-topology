import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.FirstCompletion

/-!
# Two completions are equivalent

Two completions of one functor to n-fold Segal spaces, formed value by value, receive levelwise weak
equivalences from one functor under it. So it does not matter whether the first direction of an
(n+2)-uple Segal space, whose later directions are complete, is completed before or after taking the
underlying (n+2)-fold Segal space.

## Main results

* `RefinedNotions.exists_span_of_isCompletion`
* `RefinedNotions.exists_span_underlyingSegal`
-/

universe u v w

open CategoryTheory Opposite
open HigherCat HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

namespace RefinedNotions

variable {C : Type v} [Category.{w} C] {n : ℕ}

/-- Functors to diagrams of Kan complexes under `A` with levelwise weak equivalences under `A` to
one functor have such maps from one functor. -/
theorem exists_span_of_cospan {A B R T : C ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B} {b : B ⟶ T}
    {r : A ⟶ R} {c : R ⟶ T} (hB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (hR : ∀ m K, SSet.KanComplex ((R.obj m).obj K)) (hT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (e : k ≫ b = r ≫ c) (hb : ∀ m K, IsWeakEquivalence ((b.app m).app K))
    (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K)) :
    ∃ (P : C ⥤ NUpleSimplicialSpace.{u} n) (p : A ⟶ P) (q : P ⟶ B) (q' : P ⟶ R),
      p ≫ q = k ∧ p ≫ q' = r ∧ (∀ m K, SSet.KanComplex ((P.obj m).obj K)) ∧
        (∀ m K, IsWeakEquivalence ((q.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((q'.app m).app K) := by
  let U := Functor.uncurry (C := C) (D := (Fin n → SimplexCategory)ᵒᵖ) (E := SSet.{u})
  have e' : U.map k ≫ U.map b = U.map r ≫ U.map c := by
    rw [← U.map_comp, e, U.map_comp]
  let i := Functor.currying.counitIso.app (hoPullbackFunctor (U.map b) (U.map c))
  refine ⟨_, U.preimage (hoPullbackFunctor.lift e' ≫ i.inv),
    U.preimage (i.hom ≫ hoPullbackFunctor.fst _ _), U.preimage (i.hom ≫ hoPullbackFunctor.snd _ _),
    U.map_injective ?_, U.map_injective ?_, ?_⟩
  · rw [U.map_comp, U.map_preimage, U.map_preimage, Category.assoc, i.inv_hom_id_assoc]
    exact NatTrans.ext (funext fun K => hoPullback.lift_fst (NatTrans.congr_app e' K))
  · rw [U.map_comp, U.map_preimage, U.map_preimage, Category.assoc, i.inv_hom_id_assoc]
    exact NatTrans.ext (funext fun K => hoPullback.lift_snd (NatTrans.congr_app e' K))
  · simp_rw [← forall_and]
    intro m K
    have : SSet.KanComplex ((U.obj B).obj (m, K)) := hB m K
    have : SSet.KanComplex ((U.obj R).obj (m, K)) := hR m K
    have : SSet.KanComplex ((U.obj T).obj (m, K)) := hT m K
    have h {X : C ⥤ NUpleSimplicialSpace.{u} n} (f : _ ⟶ U.obj X)
        (hf : IsWeakEquivalence (f.app (m, K))) :
        IsWeakEquivalence (((U.preimage (i.hom ≫ f)).app m).app K) :=
      (congrArg IsWeakEquivalence (NatTrans.congr_app (U.map_preimage (i.hom ≫ f)) (m, K))).mpr
        ((isWeakEquivalence_of_isIso (i.hom.app (m, K))).comp hf)
    exact ⟨kanComplex_hoPullback _ _,
      h _ (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (hc m K)),
      h _ (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hb m K) _)⟩

/-- **Two completions are equivalent.** Let two maps from one functor complete each of its values.
One functor has maps to both of their targets that are weak homotopy equivalences at every level of
every value, compatibly with the maps from the functor that is completed. -/
theorem exists_span_of_isCompletion {A B B' : C ⥤ NUpleSimplicialSpace.{u} (n + 1)} {k : A ⟶ B}
    {k' : A ⟶ B'} (h : ∀ m, IsCompletion (k.app m)) (h' : ∀ m, IsCompletion (k'.app m)) :
    ∃ (P : C ⥤ NUpleSimplicialSpace.{u} (n + 1)) (p : A ⟶ P) (q : P ⟶ B) (q' : P ⟶ B'),
      p ≫ q = k ∧ p ≫ q' = k' ∧ (∀ m K, IsWeakEquivalence ((q.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q'.app m).app K) := by
  obtain ⟨L, η, hη⟩ := exists_functor_isCompletion.{u} n
  have hA m := hη _ (h m).1
  have hL {B : C ⥤ NUpleSimplicialSpace.{u} (n + 1)} {k : A ⟶ B}
      (h : ∀ m, IsCompletion (k.app m)) :
      k ≫ Functor.whiskerLeft B η = Functor.whiskerLeft A η ≫ Functor.whiskerRight k L ∧
        (∀ m K, IsWeakEquivalence (((Functor.whiskerLeft B η).app m).app K)) ∧
          ∀ m K, IsWeakEquivalence (((Functor.whiskerRight k L).app m).app K) :=
    have hB m := hη _ (h m).2.1.1
    ⟨NatTrans.ext (funext fun m => η.naturality (k.app m)),
      fun m K => (hB m).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (h m).2.1 (hB m).2.1 K,
      fun m K => (h m).isWeakEquivalence_app_map_completion η (hA m) (hB m) K⟩
  obtain ⟨e, hb, hc⟩ := hL h
  obtain ⟨e', hb', hc'⟩ := hL h'
  obtain ⟨P, p, q, s, hq, hs, kP, wq, ws⟩ := exists_span_of_cospan
    (fun m => (h m).2.1.1.kanComplex_level) (fun m => (hA m).2.1.1.kanComplex_level)
    (fun m => (hη _ (h m).2.1.1).2.1.1.kanComplex_level) e hb hc
  obtain ⟨P', p', t, q', ht, hq', -, wt, wq'⟩ := exists_span_of_cospan kP
    (fun m => (h' m).2.1.1.kanComplex_level) (fun m => (hη _ (h' m).2.1.1).2.1.1.kanComplex_level)
    (b := s ≫ Functor.whiskerRight k' L) (k := p) (by rw [← Category.assoc, hs, e'])
    (fun m K => (ws m K).comp (hc' m K)) hb'
  exact ⟨P', p', t ≫ q, q', by rw [← Category.assoc, ht, hq], hq',
    fun m K => (wt m K).comp (wq m K), wq'⟩

/-- **The order of completing and taking underlying spaces.** Let the values of `Y` be (n+2)-uple
Segal spaces with complete later directions. Complete the underlying (n+2)-fold Segal spaces of `Y`;
or complete an equivalent functor `Z` in the first direction and take the underlying (n+2)-fold
Segal spaces of the result. Both ways give the same up to equivalence: one functor under the
underlying (n+2)-fold Segal spaces of `Z` has levelwise weak equivalences to both. -/
theorem exists_span_underlyingSegal {Z Y D B : C ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {φ : Z ⟶ Y} {i : Y ⋙ underlyingSegal (n + 1 + 1) ⟶ B} {δ : Z ⟶ D}
    (kZ : ∀ m K, SSet.KanComplex ((Z.obj m).obj K))
    (hφ : ∀ m K, IsWeakEquivalence ((φ.app m).app K)) (hY : ∀ m, IsNUpleSegal (Y.obj m))
    (hc : ∀ m (i : Fin (n + 1)), SatisfiesCSS (Y.obj m) i.succ) (hi : ∀ m, IsCompletion (i.app m))
    (hδ : IsFirstCompletion δ) :
    ∃ (P : C ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)) (p : Z ⋙ underlyingSegal (n + 1 + 1) ⟶ P)
      (q : P ⟶ B) (q' : P ⟶ D ⋙ underlyingSegal (n + 1 + 1)),
      p ≫ q = Functor.whiskerRight φ _ ≫ i ∧ p ≫ q' = Functor.whiskerRight δ _ ∧
        (∀ m K, IsWeakEquivalence ((q.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((q'.app m).app K) := by
  have kY m K : SSet.KanComplex ((Y.obj m).obj K) := (hY m).kanComplex_obj 0 K.unop
  refine exists_span_of_isCompletion
    (fun m => (hi m).levelwise_comp (kanComplex_underlyingSegal_obj _ _ (kZ m))
      (kanComplex_underlyingSegal_obj _ _ (kY m))
        (isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kZ m) (kY m) (hφ m)))
    fun m => isCompletion_underlyingSegal_map
      ((isNUpleSegal_iff_of_levelwise _ (kZ m) (kY m) (hφ m)).2 (hY m)) (fun i k => ?_) (hδ m)
  exact (isCompleteSegalSpace_iff_of_levelwise (Functor.whiskerLeft (sliceFunctor _ _).op (φ.app m))
    (fun _ => kZ m _) (fun _ => kY m _) fun _ => hφ m _).2 (hc m i k)

end RefinedNotions
