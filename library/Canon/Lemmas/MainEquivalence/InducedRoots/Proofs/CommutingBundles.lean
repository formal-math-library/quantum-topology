import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.MovedComparisons
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Comparisons on bundles with points commute with arrows

Comparisons of readings that commute with arrows do so on bundles with points.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.Commutes.onBundles`: they commute with arrows.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement SSet SatakeTheory.ModuleFibre LanglandsSpectral
  DerivedGeometry
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.Tori (bunHopfMap)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The category with two objects and one arrow. -/
abbrev TwoSlots : Type (u + 1) := InducedCategory (Fin 2) (ULift.down : ULift.{u + 1} (Fin 2) → _)

/-- One of its objects comes first. -/
def isInitialTwo : IsInitial (C := TwoSlots.{u}) ⟨0⟩ :=
  IsInitial.ofUniqueHom (fun x => InducedCategory.homMk (homOfLE (Fin.zero_le x.down)))
    fun _ _ => rfl

/-- The other one comes last. -/
def isTerminalTwo : IsTerminal (C := TwoSlots.{u}) ⟨1⟩ :=
  IsTerminal.ofUniqueHom (fun x => InducedCategory.homMk (homOfLE (Fin.le_last x.down)))
    fun _ _ => rfl

/-- What holds for the arrow of all functors holds for all arrows. -/
theorem arrow_induction {C : Type*} [Category* C] {P : ∀ {A B : C}, (A ⟶ B) → Prop}
    (h : ∀ s : TwoSlots.{u} ⥤ C, P (s.map (isInitialTwo.to ⟨1⟩))) {A B : C} (f : A ⟶ B) : P f :=
  h (inducedFunctor _ ⋙ ComposableArrows.mk₁ f)

section Move

variable {S B E D P₁ P₂ : Type*} [Category* S] [Category* B] [Category* E]
  [Category* D] [Category* P₁] [Category* P₂] {q₁ : P₁ ⥤ S} {q₂ : P₂ ⥤ S} {κ : B ⥤ S}
  {s : E ⥤ B} {κs : E ⥤ S} {hs₁ hs₂ : s ⋙ κ = κs}
  {S₁ : BaseChange κ q₁ ⥤ D} {S₂ : BaseChange κ q₂ ⥤ D} {F : BaseChange κs q₂ ⥤ D}
  {e e' : E} {x₁ y₁ : P₁} {x₂ y₂ : P₂} {k₁ : q₁.obj x₁ = κs.obj e} {k₂ : q₂.obj x₂ = κs.obj e}
  {l₁ : q₁.obj y₁ = κs.obj e'} {l₂ : q₂.obj y₂ = κs.obj e'}
  {f : (moveBase q₁ s hs₁ ⋙ S₁).obj ⟨e, x₁, k₁⟩ ⟶ F.obj ⟨e, x₂, k₂⟩}
  {f' : (moveBase q₁ s hs₁ ⋙ S₁).obj ⟨e', y₁, l₁⟩ ⟶ F.obj ⟨e', y₂, l₂⟩}
  {θ : F ≅ moveBase q₂ s hs₂ ⋙ S₂} {u : e ⟶ e'} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂}
  {i₁ : q₁.IsHomLift (κs.map u) a₁} {i₂ : q₂.IsHomLift (κs.map u) a₂}
  {j₁ : q₁.obj x₁ = κ.obj (s.obj e)} {j₂ : q₂.obj x₂ = κ.obj (s.obj e)}
  {j₁' : q₁.obj y₁ = κ.obj (s.obj e')} {j₂' : q₂.obj y₂ = κ.obj (s.obj e')}
  {m₁ : q₁.IsHomLift (κ.map (s.map u)) a₁} {m₂ : q₂.IsHomLift (κ.map (s.map u)) a₂}

/-- Composites with isomorphisms of functors commute with arrows over moved bases. -/
theorem map_comp_app_moveBase
    (h : (moveBase q₁ s hs₁ ⋙ S₁).map
        (⟨u, a₁, i₁⟩ : (⟨e, x₁, k₁⟩ : BaseChange κs q₁) ⟶ ⟨e', y₁, l₁⟩) ≫ f' =
      f ≫ F.map (⟨u, a₂, i₂⟩ : (⟨e, x₂, k₂⟩ : BaseChange κs q₂) ⟶ ⟨e', y₂, l₂⟩)) :
    S₁.map (⟨s.map u, a₁, m₁⟩ : (⟨s.obj e, x₁, j₁⟩ : BaseChange κ q₁) ⟶ ⟨s.obj e', y₁, j₁'⟩) ≫
        (f' ≫ θ.hom.app ⟨e', y₂, l₂⟩ : S₁.obj ⟨s.obj e', y₁, j₁'⟩ ⟶ S₂.obj ⟨s.obj e', y₂, j₂'⟩) =
      (f ≫ θ.hom.app ⟨e, x₂, k₂⟩ : S₁.obj ⟨s.obj e, x₁, j₁⟩ ⟶ S₂.obj ⟨s.obj e, x₂, j₂⟩) ≫
        S₂.map (⟨s.map u, a₂, m₂⟩ : (⟨s.obj e, x₂, j₂⟩ : BaseChange κ q₂) ⟶
          ⟨s.obj e', y₂, j₂'⟩) := by
  let v : (⟨e, x₂, k₂⟩ : BaseChange κs q₂) ⟶ ⟨e', y₂, l₂⟩ := ⟨u, a₂, i₂⟩
  have h₁ := congrArg (· ≫ θ.hom.app ⟨e', y₂, l₂⟩) h
  refine (Category.assoc _ _ _).symm.trans (h₁.trans ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (θ.hom.naturality v)).trans (Category.assoc _ _ _).symm)))

end Move

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))}
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ')) {n : ℕ}
  {z₁ y₁ : ((truncation 2).obj
    (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory}
  {z₂ y₂ : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  {c : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs z₁ z₂}
  {d : Comparison (sourceReadings i hG hM hA') (inducedReadings i hG hM hA) moduleOutputs y₁ y₂}
  {a₁ : z₁ ⟶ y₁} {a₂ : z₂ ⟶ y₂} (h : c.Commutes d a₁ a₂)

variable {E : Type (u + 1)} [Category.{0} E] {s : E ⥤ ModuleSlots.{u} (Fin n)} {e₀ e₁ : E}
  {h₀ : IsInitial e₀} {h₁ : IsTerminal e₁}
  {t : (rootedTuples L' n).toBasedCategory ⥤ᵇ (imagedPrestack _
      (InducedPair.exists_isHomLift (i := i) hG hM) (InducedPair.existsUnique_factor (i := i) hG hM)
        (endsOperation (Ψ := s ⋙ ModuleSlots.forget (Fin n)) h₀
          (ModuleOperation.modulePosition _))).toBasedCategory}
  (ht : (RootTuple.underEnds ((ModuleSlots.position (Fin n)).along s) h₀ h₁ fun _ _ =>
        ModuleOperation.positionsMap_modulePosition _).prod t.toFunctor ⋙
      ImagedObject.imageFunctor _ _ (isStronglyCocartesian_of_factors _
        (InducedPair.existsUnique_factor (i := i) hG hM)) = pairsOfBundles i s)

include h in
/-- They commute with arrows between the tuples. -/
theorem Comparison.Commutes.atBundles {e e' : E} (f : e ⟶ e') (k₁ k₂ l₁ l₂)
    (i₁ : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).IsHomLift
      ((ModuleSlots.forget _).map (s.map f)) a₁)
    (i₂ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((ModuleSlots.forget _).map (s.map f)) a₂) :
    (bundleReadings hA' n).map
          (⟨s.map f, a₁, i₁⟩ : (⟨s.obj e, z₁, k₁⟩ : BaseChange _ _) ⟶ ⟨s.obj e', y₁, l₁⟩) ≫
        d.atBundles hA hA' ht e' l₁ l₂ = c.atBundles hA hA' ht e k₁ k₂ ≫
      (bundleReadings hA n ⋙ mapHo (pullValues (deRhamMap (inducedBundles i n)))).map
        (⟨s.map f, a₂, i₂⟩ : (⟨s.obj e, z₂, k₂⟩ : BaseChange _ _) ⟶ ⟨s.obj e', y₂, l₂⟩) := by
  have key := Comparison.Commutes.through (Z := moduleOutputs)
    (N := mapHo (pullValues (deRhamMap t))) rfl (sourceReadings_pairsOfBundles hA' ht)
    (inducedReadings_pairsOfBundles hA ht) h f k₁ k₂ l₁ l₂ i₁ i₂
  delta Comparison.atBundles
  exact map_comp_app_moveBase key

include h in
/-- **Comparisons on bundles with points** commute with arrows. -/
theorem Comparison.Commutes.onBundles {Y Y' : ModuleSlots.{u} (Fin n)} (f : Y ⟶ Y') (k₁ k₂ l₁ l₂)
    (i₁ : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).IsHomLift
      ((ModuleSlots.forget _).map f) a₁)
    (i₂ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((ModuleSlots.forget _).map f) a₂) :
    (bundleReadings hA' n).map (⟨f, a₁, i₁⟩ : (⟨Y, z₁, k₁⟩ : BaseChange _ _) ⟶ ⟨Y', y₁, l₁⟩) ≫
        d.onBundles hA hA' Y' l₁ l₂ = c.onBundles hA hA' Y k₁ k₂ ≫
      (bundleReadings hA n ⋙ mapHo (pullValues (deRhamMap (inducedBundles i n)))).map
        (⟨f, a₂, i₂⟩ : (⟨Y, z₂, k₂⟩ : BaseChange _ _) ⟶ ⟨Y', y₂, l₂⟩) := by
  refine arrow_induction.{u} (P := fun {A B} g => ∀ (k₁ k₂ l₁ l₂)
      (i₁ : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).IsHomLift
        ((ModuleSlots.forget _).map g) a₁)
      (i₂ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
        ((ModuleSlots.forget _).map g) a₂),
      (bundleReadings hA' n).map (⟨g, a₁, i₁⟩ : (⟨A, z₁, k₁⟩ : BaseChange _ _) ⟶ ⟨B, y₁, l₁⟩) ≫
          d.onBundles hA hA' B l₁ l₂ = c.onBundles hA hA' A k₁ k₂ ≫
        (bundleReadings hA n ⋙ mapHo (pullValues (deRhamMap (inducedBundles i n)))).map
          (⟨g, a₂, i₂⟩ : (⟨A, z₂, k₂⟩ : BaseChange _ _) ⟶ ⟨B, y₂, l₂⟩)) ?_ f k₁ k₂ l₁ l₂ i₁ i₂
  intro s k₁ k₂ l₁ l₂ i₁ i₂
  have ht := (exists_pairsOfBundles i hG hM s isInitialTwo isTerminalTwo).choose_spec
  have key := h.atBundles hA hA' ht (isInitialTwo.to ⟨1⟩) k₁ k₂ l₁ l₂ i₁ i₂
  exact (congrArg (_ ≫ ·) (d.atBundles_eq hA hA' ht ⟨1⟩ l₁ l₂).symm).trans
    (key.trans (congrArg (· ≫ _) (c.atBundles_eq hA hA' ht ⟨0⟩ k₁ k₂)))

end SatakeTheory.MainEquivalence
