import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.BundlePairs

/-!
# Images of bundles with points

Bundles with points are chains with chosen images at all operations between some tuples.  The image
at the identity of one of these tuples depends on this tuple alone.

## Main results

* `SatakeTheory.MainEquivalence.image_pairsOfBundles`: the image at the identity of a tuple.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Functors on products, at one object. -/
theorem sectR_comp_prod {A B C D P : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* P] (T : P ⥤ B) (U : A ⥤ C) (I : C × B ⥤ D) (a : A) :
    T ⋙ CategoryTheory.Prod.sectR (U.obj a) B ⋙ I =
      CategoryTheory.Prod.sectR a P ⋙ U.prod T ⋙ I := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun z => I.map (Prod.mkHom z (T.map f))) (U.map_id a).symm

variable {E : Type (u + 1)} [Category.{0} E] {n : ℕ} {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}

/-- The identity of a tuple, at the module. -/
abbrev slotIdentity (s : E ⥤ ModuleSlots.{u} (Fin n)) (e : E) :
    KeptOperation ((ModuleSlots.position (Fin n)).along s) :=
  ⟨e, e, 𝟙 e, (0 : Fin 1)⟩

/-- The identities of tuples are their positions. -/
theorem underEnds_slotIdentity (e : E) :
    (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).obj (slotIdentity s e) =
      Under.mk (((RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).obj e).toPosition (0 : Fin 1)) := by
  have key : ∀ {ρ : HeckeOperation.{u}} {Y : HeckeActionOperad.{u + 1}} {m : Y ⟶ Y} (_ : m = 𝟙 Y)
      {r} {a : ρ.src ⟶ Y} {b : Y ⟶ ρ.tgt} {h h' h₁ h₁'},
      (Under.mk (Y := (⟨Y, Y, m, r⟩ : HeckeOperation.{u})) ⟨a, b, h, h'⟩ : Under ρ) =
        (Under.mk (Y := Operation.identity Y r) ⟨a, b, h₁, h₁'⟩ : Under ρ) := by
    rintro _ _ _ rfl _ _ _ _ _ _ _
    rfl
  exact key ((s ⋙ ModuleSlots.forget (Fin n)).map_id e)

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}

/-- **The images of bundles with points** at one tuple. -/
theorem image_pairsOfBundles {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
    (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s) (e : E) :
    t.toFunctor ⋙ CategoryTheory.Prod.sectR (Under.mk
        (((RootTuple.ofEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
          ModuleOperation.positionsMap_modulePosition _).obj e).toPosition (0 : Fin 1))) _ ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) =
    CategoryTheory.Prod.sectR (slotIdentity s e) _ ⋙ pairsOfBundles i s := by
  rw [← ht, ← underEnds_slotIdentity]
  exact sectR_comp_prod _ _ _ _

end SatakeTheory.MainEquivalence

end
