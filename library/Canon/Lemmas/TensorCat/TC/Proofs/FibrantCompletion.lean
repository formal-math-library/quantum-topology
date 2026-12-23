import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.ObjectwiseFactorization

/-!
# Extending completions into injectively fibrant diagrams

Let `W ⟶ X` be a levelwise weak equivalence.  A map that completes the values of `W` and has an
injectively fibrant target extends to `X`, up to homotopy, and the extension completes the values
of `X`.

## Main results

* `HigherCat.IsCompletion.of_levelwise_cospan`: changing the source of a completion.
* `HigherCat.exists_completion_of_levelwise`: the extension.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherCat

variable {n : ℕ}

/-- Replacing the source of a completion along levelwise weak equivalences gives completions. -/
theorem IsCompletion.of_levelwise_cospan {W X M Y : NUpleSimplicialSpace.{u} n} {i : W ⟶ M}
    {s : X ⟶ M} {h : M ⟶ Y} (hc : IsCompletion (i ≫ h)) (hi : ∀ K, IsWeakEquivalence (i.app K))
    (hs : ∀ K, IsWeakEquivalence (s.app K)) (kX : ∀ K, SSet.KanComplex (X.obj K)) :
    IsCompletion (s ≫ h) := by
  obtain ⟨R, N, hR, hN⟩ := exists_kanReplacement_functor.{u} n
  have h₁ : IsCompletion (R.map i ≫ R.map h) := R.map_comp i h ▸
    hc.of_levelwise_square (N.naturality (i ≫ h)) (hN W) (hN Y) (hR W) (hR Y)
  have h₂ : IsCompletion (R.map h) := h₁.of_levelwise_square (a := R.map i) (b := 𝟙 _)
    (Category.comp_id _) (fun K => (isWeakEquivalence_map_app_iff hN i K).2 (hi K))
    (fun K => isWeakEquivalence_id _) (hR M) (hR Y)
  have h₃ : IsCompletion (R.map (s ≫ h)) := (R.map_comp s h).symm ▸
    h₂.levelwise_comp (hR X) (hR M) fun K => (isWeakEquivalence_map_app_iff hN s K).2 (hs K)
  have hX : IsNFoldSegal X := (isNFoldSegal_iff_of_levelwise (N.app X) kX (hR X) (hN X)).2 h₃.1
  exact ⟨hX, hc.2.1, (isDwyerKanEquivalence_iff_of_levelwise (N.naturality (s ≫ h)) hX hc.2.1.1
    h₃.1 h₃.2.1.1 (hN X) (hN Y) kX (fun K => hc.2.1.2.1 K.unop) (hR X) (hR Y)).2 h₃.2.2⟩

/-- Into an injectively fibrant diagram, maps extend along levelwise weak equivalences up to
homotopy, and completions to completions. -/
theorem exists_completion_of_levelwise {W X : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Z : Canon.GammaSpace.{u} n} (hZ : Canon.IsInjectivelyFibrant Z) (α : W ⟶ X)
    (kX : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K)) (f : W ⟶ ofGammaSpace Z)
    (hf : ∀ m, IsCompletion (f.app m)) :
    ∃ g : X ⟶ ofGammaSpace Z, (∀ m, IsCompletion (g.app m)) ∧
      ∀ m K (w : ((W.obj m).obj K) _⦋0⦌),
        SSet.π₀.mk (((g.app m).app K).app _ (((α.app m).app K).app _ w)) =
          SSet.π₀.mk (((f.app m).app K).app _ w) := by
  obtain ⟨M, i, s, r, hir, hsr, hi, hiw, -, hsw⟩ := exists_factorization
    (toGammaSpaceMap α) fun j => hα _ j.2
  have hM : Mono i := NatTrans.mono_of_mono_app i
  obtain ⟨h, hh⟩ := hZ i hM (fun j => (isWeakEquivalence_iff _).2 (hiw j))
    (toGammaSpaceMap f ≫ (toGammaSpaceOfGammaSpace Z).hom)
  obtain ⟨g, hg⟩ := exists_toGammaSpaceMap_eq
    (s ≫ h ≫ (toGammaSpaceOfGammaSpace Z).inv : toGammaSpace X ⟶ toGammaSpace (ofGammaSpace Z))
  have ir (j) : IsWeakEquivalence (r.app j) := by
    refine IsWeakEquivalence.of_comp_left (hsw j) ?_
    rw [← NatTrans.comp_app, hsr]
    exact isWeakEquivalence_id _
  have hg' (m : SegalGamma) K :
      (g.app m).app K = s.app (toCanonGamma.obj m, K) ≫ h.app (toCanonGamma.obj m, K) := by
    refine (NatTrans.congr_app hg (toCanonGamma.obj m, K)).trans ?_
    change s.app _ ≫ h.app _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have hf' (m : SegalGamma) K :
      (f.app m).app K = i.app (toCanonGamma.obj m, K) ≫ h.app (toCanonGamma.obj m, K) := by
    refine Eq.trans ?_ (NatTrans.congr_app hh (toCanonGamma.obj m, K)).symm
    exact (Category.comp_id _).symm
  refine ⟨g, fun m => ?_, fun m K w => ?_⟩
  · let L := (Functor.curry.map h).app (toCanonGamma.obj m)
    have ei : f.app m = ((toGammaSpaceLevel W m).inv ≫
        (Functor.curry.map i).app (toCanonGamma.obj m)) ≫ L := NatTrans.ext (funext fun K =>
      (hf' m K).trans (congrArg (· ≫ h.app _) (Category.id_comp _).symm))
    have es : g.app m = ((toGammaSpaceLevel X m).inv ≫
        (Functor.curry.map s).app (toCanonGamma.obj m)) ≫ L := NatTrans.ext (funext fun K =>
      (hg' m K).trans (congrArg (· ≫ h.app _) (Category.id_comp _).symm))
    rw [es]
    refine (ei ▸ hf m).of_levelwise_cospan (fun K => ?_) (fun K => ?_) (kX m)
    · exact (isWeakEquivalence_of_isIso _).comp (hiw _)
    · exact (isWeakEquivalence_of_isIso _).comp (hsw _)
  · rw [hg', hf']
    refine (SSet.mapπ₀_mk (h.app (toCanonGamma.obj m, K)) _).symm.trans (Eq.trans (congrArg _
      ((ir (toCanonGamma.obj m, K)).bijective_mapπ₀.1 ?_)) (SSet.mapπ₀_mk _ _))
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm)
    exact (congrArg (fun t => t.app (op ⦋0⦌) (((α.app m).app K).app _ w))
      (NatTrans.congr_app hsr (toCanonGamma.obj m, K))).trans
      (congrArg (fun t => t.app (op ⦋0⦌) w)
        (NatTrans.congr_app hir (toCanonGamma.obj m, K))).symm

end HigherCat
