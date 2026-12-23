/-
Bimodule functors of diagrams with fixed ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleTransformations
import Canon.Lemmas.PrTensor.Proofs.LineReadings.OneColour
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Transformations

/-!
# Bimodule functors of diagrams with fixed ends

A transformation between the diagrams of two presentable bimodule categories which is an identity at
both ends comes from a functor of bimodules, up to an isomorphism which is an identity at the ends.

## Main results

* `PrTensor.exists_moritaHom_trans_iso`: the functor of bimodules of such a transformation.
-/

universe w

noncomputable section

open CategoryTheory Simplicial BraidedDualizability.TensModel Published2.DuskinNerve
open BraidedDualizability.TensModel.LevelCondition
open BraidedDualizability.TensModel.TensorCatBimodule
open ComparisonTheorems.TCPresentation (Diagrams chainPair chainShape chainVertex endMap
  endMap_chainVertex)
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor)

namespace PrTensor

variable {k : Type w} [Field k]

/-- The functor of an identity is an equivalence. -/
theorem isEquivalence_eqToHom {K : SSet.{w + 2}} {X Y : Diagrams K (PrOp2.{w} k)} (h : X = Y)
    (s : K _⦋0⦌) : (Diagrams.Trans.app (eqToHom h) s).functor.IsEquivalence := by
  subst h
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- The functors at the ends of a transformation which is an identity there are equivalences. -/
theorem isEquivalence_of_ends {X Y : Diagrams (chainShape.{w + 2} 1) (PrOp2.{w} k)} {σ : X ⟶ Y}
    (hσ : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) (i : Fin 2) :
    (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, (SimplexCategory.δ j : (⦋0⦌ : SimplexCategory) ⟶
      ⦋1⦌).toOrderHom.comp (chainPair (le_refl (0 : Fin 1))) = chainPair (le_refl i) := by
    refine ⟨![1, 0] i, OrderHom.ext _ _ (funext fun q => ?_)⟩
    fin_cases i <;> fin_cases q <;> rfl
  rw [← hj, ← endMap_chainVertex]
  obtain ⟨h, hσ⟩ := hσ j
  have key : ∀ τ : restrictObj (endMap j) X ⟶ restrictObj (endMap j) Y, τ = eqToHom h →
      (τ.app (chainVertex (chainPair (le_refl (0 : Fin 1))))).functor.IsEquivalence := by
    rintro _ rfl
    exact isEquivalence_eqToHom h _
  exact key _ hσ

section Functor

variable {C D : Canon.TensorCat.{w, w, w + 1} k}
  {M N : Canon.TensorCatBimodule C D}
  {X Y : Diagrams (chainShape.{w + 2} 1) (PrOp2.{w} k)}
  (ρ : PointReading ((moritaLevel M).1.collage (fullColour 1)) X.as)
  (ρ' : PointReading ((moritaLevel N).1.collage (fullColour 1)) Y.as)
  {Φ : LevelHom (moritaLevel M).1 (moritaLevel N).1 ⥤ (X ⟶ Y)}
  (e : Φ ⋙ readFunctor ρ.trans ≅ atPoint _ _ ⋙ writeFunctor ρ')
  {Φ₀ : ∀ i : Fin 2, LevelHom
    ((moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
    ((moritaLevel N).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
      (restrictObj (endMap i) X ⟶ restrictObj (endMap i) Y)}
  (hr : ∀ i, Φ ⋙ restrictFunctor (endMap i) X Y = endFunctor _ _ i ⋙ Φ₀ i)

include e hr

/-- A transformation which is an identity at both ends comes from a functor of bimodules. -/
theorem exists_moritaHom_trans_iso [∀ i, (Φ₀ i).Full] [∀ i, (Φ₀ i).Faithful]
    (hΦ : ∀ G, KeepsIndices (Φ.obj G))
    {K : ∀ i, LevelHom
      ((moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      ((moritaLevel N).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)}
    (h₁ : K 1 ≍ LevelHom.id (LevelData.ofCollage (TensorCat.collage C)))
    (h₀ : K 0 ≍ LevelHom.id (LevelData.ofCollage (TensorCat.collage D)))
    (hK : ∀ i, ∃ h, (Φ₀ i).obj (K i) = eqToHom h) {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (hσ' : ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h) :
    ∃ (F : BimHom k C.carrier D.carrier M.carrier N.carrier)
      (β : Φ.obj ((moritaHom M N).obj F) ≅ σ),
        ∀ i, ∃ h, (restrictFunctor (endMap i) X Y).map β.hom = eqToHom h := by
  have := isEquivalence_atPoint (L := (moritaLevel M).1) (L' := (moritaLevel N).1)
    (moritaLevel M).2.1 (moritaLevel M).2.2 (moritaLevel N).2.2
  obtain ⟨_, ⟨g⟩⟩ := ρ.exists_writeFunctor_obj_iso ρ' hσ (isEquivalence_of_ends hσ')
  obtain ⟨G, ⟨α⟩⟩ := exists_iso_of_written ρ.trans ρ.isEquivalence_spine e hΦ hσ g
  refine exists_obj_moritaHom_iso hr α (K := K) (fun i ↦ ?_) h₁ h₀
  obtain ⟨_, h⟩ := hσ' i
  obtain ⟨_, h'⟩ := hK i
  exact h.trans h'.symm

end Functor

end PrTensor
