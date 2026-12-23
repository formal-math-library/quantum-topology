import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.GeneratedModules
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafProducts

/-!
# Crystals keep couniversal arrows to generated modules

A word `W₁` keeps the couniversal arrows to the value of a word `W₂` at a module, if `W₂` and the
product of `W₁` and `W₂` keep the couniversal arrows to that module.  Let colours be embedded in a
family of modules.  The words of crystals on tuples of points keep the couniversal arrows from
colours to all modules, if they keep the arrows to a set of modules whose values under crystals
generate all modules under colimits.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.KeepsCouniversal.of_wordProduct`: values of words.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_values`: all modules.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  SegalAction AlgebraicGeometry
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.Operators (exists_tensorProduct)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

section

variable {𝒟 𝒜 𝒳 𝒩 𝒢 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  [Category* 𝒢] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {F : LinearHom q r r'} {hr : IsTensored q r o T}
  {hr' : IsTensored q r' o T} {t : 𝒢 ⥤ (r ⋙ q).Fiber o} {W W₁ W₂ : Word q o T}
  {n : (r' ⋙ q).Fiber o}

/-- **Words keep the couniversal arrows to values of words**, if their products do so. -/
theorem KeepsCouniversal.of_wordProduct (P : WordProduct W W₁ W₂)
    (h : KeepsCouniversal F hr hr' t W n) (h₂ : KeepsCouniversal F hr hr' t W₂ n)
    (hW : ∀ {V V' : (r ⋙ q).Fiber o} {v : V ⟶ V'}, IsColocal t v →
      IsColocal t (valueMap hr (𝟙 W₁) v))
    {U₀ : (r ⋙ q).Fiber o} {e₀ : F.fibreFunctor.obj U₀ ⟶ n}
    (he₀ : ∀ V, Function.Bijective fun d : V ⟶ U₀ => F.fibreFunctor.map d ≫ e₀) :
    KeepsCouniversal F hr hr' t W₁ (hr'.valueFiber W₂ n) := by
  intro U e he G
  obtain ⟨v, hv⟩ := (he _).2 (actHom F hr hr' W₂ e₀)
  have hvc : IsColocal t v := fun G => by
    refine (Function.Bijective.of_comp_iff' (he _) _).1 ((congrArg Function.Bijective
      (funext fun d => ?_)).mp (h₂ he₀ G))
    dsimp at hv ⊢
    rw [← hv, Functor.map_comp, Category.assoc]
  refine (Function.Bijective.of_comp_iff _ (hW hvc G)).1 ?_
  have key := ((P.iso hr' n).homToEquiv.bijective.comp (h he₀ G)).comp
    (P.iso hr U₀).symm.homToEquiv.bijective
  refine (congrArg Function.Bijective (funext fun d => ?_)).mp key
  have h₁ := P.map_iso_comp F hr hr' e₀
  have h₂ := map_valueMap_comp_actHom F hr hr' W₁ v e
  dsimp at hv h₁ h₂ ⊢
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, h₂, hv,
    ← h₁, ← Functor.map_comp_assoc]
  simp

end

namespace CoarseFunctor

open LabelledOperator ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hq : IsCoCartesianFibration q) (hR : IsCoCartesianFibration (representationFamily.proj X B))
  (hcol : col ≫ representationFamily.proj X B = q ≫ nerveMap PlainOperator.colours)

/-- **Crystals keep couniversal arrows**, if they keep those to a set of modules whose values under
crystals generate all modules under colimits. -/
theorem keepsCouniversal_of_values
    (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
      (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (hten' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X B))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
    -- the modules
    {N : SSet.{u + 1}} {M : N ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))} (hM : IsEquivalence M)
    {a : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗ N ⟶
      fibre (pullback.snd q (nerveMap relabel))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _)
      (fst _ _ ≫ P))
    (haM : Carries (pullback.snd q (nerveMap relabel))
      (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m).toModuleAlone a (snd _ _ ≫ M))
    {b : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗ N ⟶
      fibre (pullback.snd q (nerveMap relabel)) (nerveEquiv.symm _)}
    (hb : Carries (pullback.snd q (nerveMap relabel)) (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a b)
    (hb' : PreservesColimitsInEachVariable.{u} b)
    {c : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⊗ N ⟶
      fibre (pullback.snd (representationFamily.proj X B) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm _)}
    (hc : Carries (pullback.snd (representationFamily.proj X B) (nerveMap LabelledOperator.colours))
      (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c)
    (hc' : PreservesColimitsInEachVariable.{u} c)
    (hadj : SSet.PreservesSmallColimits.{u} (fibreMap Y.adjoint Y.isOver.2.1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))
    -- the test colours
    {𝒢 : Type*} [Category* 𝒢] {τ : 𝒢 ⥤ (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj _)).Fiber
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)} {Z : SSet.{u + 1}} [Quasicategory Z]
    {G : (fibre (pullback.snd (representationFamily.proj X B) (nerveMap colours))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) ⟶ Z}
    (hG : SSet.PreservesSmallColimits.{u} G)
    (hτ : ∀ {x y} (f : x ⟶ y),
      IsColocal τ ((hoFibre Y.keptMap_comp _).map f) ↔ IsIso ((mapHo G).map f))
    -- the generators
    {S : Set (N _⦋0⦌)} (hS : GeneratesUnderColimits (fun K => ∀ n, Small.{u} (K.obj n)) S) :
    let F := Y.orbitHom hq hR hcol
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    (∀ V {v v'} {e : v ⟶ v'}, IsColocal τ e → IsColocal τ (valueMap hten (𝟙 (w.obj V)) e)) →
      (∀ x ∈ S, ∃ V n₀, (∀ V', KeepsCouniversal F hten hten' τ (w.obj V') n₀) ∧
        Nonempty (hten'.valueFiber (w.obj V) n₀ ≅
          (mapHo M ⋙ hoFibre (moduleColours_comp hcol) _).obj (hoObj x))) →
        ∀ V n, KeepsCouniversal F hten hten' τ (w.obj V) n := by
  intro F w hW h V n
  have := hM.1
  have := hq.1
  have : InnerFibration (pullback.snd q (nerveMap relabel)) :=
    (IsCoCartesianFibration.of_isPullback (.of_hasPullback _ _) hq).1
  have := Y.quasicategory_relabelled
  let E := mapHo M ⋙ hoFibre (moduleColours_comp hcol)
    (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m)
  have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM
  obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective (E.objPreimage n)
  obtain ⟨V, rfl⟩ := HomotopyCategory.mk_surjective V
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT⟩ := exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} m)))
  let V₁ := (underlyingPullback (spreadProj X B (Labels.{u} m))).app (op ⦋0⦌) V
  have h₀ := (preservesSmallColimits_iff _).1
    (PresentableObj.preservesSmallColimits_comp (hc'.2 V₁) hG)
  have h₁ := (preservesSmallColimits_iff _).1 (PresentableObj.preservesSmallColimits_comp
    (PresentableObj.preservesSmallColimits_comp (hb'.2 V₁) hadj) hG)
  have key := Y.keepsCouniversal_of_generators hq hR hcol hten hten' ht ha haM hb hc (G := G) hτ
    hS V₁ h₀ h₁ (fun y hy => by
      obtain ⟨V', n₀, hn₀, ⟨i⟩⟩ := h y hy
      obtain ⟨Q, -⟩ := exists_wordProducts_pullback (spreadProj X B (Labels.{u} m)) hT hP ht V
      have he := bijective_counitHom (F := F) Y.adjunction.homotopyCategoryAdjunction
        (Y.isHomLift_adjoint hcol) (Y.isHomLift_counit hcol) n₀
      exact ((hn₀ _).of_wordProduct (Q.product V') (hn₀ _) (hW _) he).of_iso i) x
  refine KeepsCouniversal.of_iso key (eqToIso ?_ ≪≫ E.objObjPreimageIso n)
  rw [← hx]
  rfl

end CoarseFunctor

end SatakeTheory
