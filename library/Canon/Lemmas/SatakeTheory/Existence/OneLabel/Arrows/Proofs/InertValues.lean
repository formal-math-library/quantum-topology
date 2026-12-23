import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.Proofs.UniversalArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionArrows

/-!
# Evaluation of universal arrows to parts of a tuple

An evaluation of sheaves on the local Hecke spaces takes universal arrows over operators whose
outputs have one input each to universal arrows.

## Main results

* `SatakeTheory.PlacedPoints.isUniversalArrow_values_moveHom`: values of moves of the level.
* `SatakeTheory.PlacedPoints.Evaluation.isUniversalArrow_map`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Sections
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras)

namespace SatakeTheory.PlacedPoints

section

variable {J O : Type (u + 1)} [Category.{0} J] [Category.{0} O] {D : J ⥤ O}
  {π : O ⥤ FinPtd.{u + 1}} {B E W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{u + 1}} {a : K ⟶ B} (H : PlacedPoints D ω β a) [Quasicategory B]
  (hq : IsCoCartesianFamily p) {n : ℕ} {σ : ComposableArrows J n} {s : partPoints ω (σ ⋙ D) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) {i l l' j : Fin (n + 1)} (hil : i ≤ l)
  (hll : l ≤ l') (hlj : l' ≤ j) (r : Fin ((D ⋙ π).obj (σ.obj j)).card)

/-- The value of a move of the level is universal if the section takes the move at each point to a
coCartesian edge. -/
theorem isUniversalArrow_values_moveHom (h : ∀ x hx, IsCoCartesianEdge p
      ((moveEdge (σ := σ ⋙ D) hil hll hlj r x hx).map s).edge) :
    Operators.IsUniversalArrow (sectionsIndex p a)
      ((H.values hq hs).functor.map (moveHom (π := D ⋙ π) σ hil hll hlj r)) := by
  let Γ := SubOperation.along D π σ
  let f := moveHom (π := D ⋙ π) σ hil hll hlj r
  let ρ := (SubOperation.toOperation σ).obj (partAtLevel (D ⋙ π) σ hil (hll.trans hlj) r)
  let Q : SSet.{u + 1} := K ⊗ nerve (Operation (D ⋙ π))
  have h₁ : partsPoints (nerveMap Γ) (H.path σ) (H.path_toOperation σ) ≫ pullback.fst _ _ =
    snd _ _ ≫ nerveMap Γ := pullback.lift_fst _ _ _
  have h₂ : partsPoints (nerveMap Γ) (H.path σ) (H.path_toOperation σ) ≫ pullback.snd _ _ =
    H.path σ := pullback.lift_snd _ _ _
  have hf : (nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (nerve (Operation (D ⋙ π))).σ 0 (ComposableArrows.mk₀ ρ) :=
    (CategoryTheory.nerveMap_app_mk₁ _ f).trans
      ((congrArg ComposableArrows.mk₁ (toOperation_moveHom σ hil hll hlj r)).trans
        (nerve.σ₀_mk₀_eq ρ).symm)
  refine isUniversalArrow_valuesAlong_of_forall hs _ _ _ _ hq _ fun v => ?_
  let o : Q _⦋0⦌ := (v, ComposableArrows.mk₀ ρ)
  let e : (K ⊗ nerve (SubOperation (D ⋙ π) σ) : SSet.{u + 1}) _⦋1⦌ :=
    (K.σ 0 v, ComposableArrows.mk₁ f)
  have hx : ω.app _ (H.points.app (op ⦋0⦌) o) = ComposableArrows.mk₀
      ((SubOperation.toOperation (σ ⋙ D)).obj
        (partAtLevel π (σ ⋙ D) hil (hll.trans hlj) r)) :=
    Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app H.points_toOperation (op ⦋0⦌)) o)
      (b := (nerveMap (Operation.along D π)).app (op ⦋0⦌) o.2) (ComposableArrows.ext₀ rfl)
  have he : (K ◁ nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌) e = Q.σ 0 o :=
    Prod.ext rfl hf
  refine (congrArg (fun t => IsCoCartesianEdge p (s.app (op ⦋1⦌) t)) ?_).mpr (h _ hx)
  exact pullback_simplex_ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e).trans
      ((CategoryTheory.nerveMap_app_mk₁ Γ f).trans (fst_moveEdge ..).symm))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) e).trans
      (((congrArg (H.points.app (op ⦋1⦌)) he).trans (SSet.σ_naturality_apply ..)).trans
        (snd_moveEdge ..).symm))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [SSet.Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  [SSet.Quasicategory (correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k))]
  {J : Type (u + 1)} [Category.{0} J] {D : J ⥤ FactorisationOperad.{u + 1}} {K : SSet.{u + 1}}
  {a : K ⟶ DGAlgebra k} {P : PlacedPoints D (spaceOperations k H X) (spaceAlgebras k H X) a}
  (V : P.Evaluation hq)

include hH in
/-- **Universal arrows to parts of a tuple** have universal values. -/
theorem Evaluation.isUniversalArrow_map
    {x y : PlacedPoints.PlacedSections D (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k)} {φ : x ⟶ y}
    (hφ : (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k))).IsStronglyCocartesian (D.map φ.place) φ.hom)
    (hone : ∀ b, ∃! p, InfinityCat.positionMap FactorisationOperad.toFinPtd (D.map φ.place) p =
      some b) :
    Operators.IsUniversalArrow (sectionsIndex _ a) (V.functor.map φ) := by
  have hF : IsCoCartesianFibration (correspondenceFamily.proj (spaceOperations k H X)
    (spaceAlgebras k H X) (moduleFamilyProj k)) := isCoCartesianFibration_localHeckeSheaves hH
  revert hφ hone
  refine hom_induction (P := fun {x y} φ => (indexFunctor (correspondenceFamily.proj
    (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))).IsStronglyCocartesian
      (D.map φ.place) φ.hom → (∀ b, ∃! p, InfinityCat.positionMap FactorisationOperad.toFinPtd
        (D.map φ.place) p = some b) → Operators.IsUniversalArrow _ (V.functor.map φ))
    (fun σ s hs hφ hone => ?_) φ
  let e := Edge.mk (X := correspondenceFamily (spaceOperations k H X)
    (spaceAlgebras k H X) (moduleFamilyProj k)) ⟨σ ⋙ D, s, hs⟩ rfl rfl
  have hu := isUniversalLocalEdge_of_isCoCartesianEdge hH
    (SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hF e
      (D.map (σ.map (homOfLE (Fin.zero_le 1)))) (he := hφ))
  have hp (i : Fin 2) := (V.isLevelTuple (σ := σ.whiskerLeft (edgeFace i).monotone.functor)
    (hs.restrict _ _ _ (edgeFace i))).comp_eqToHom (P.values_restrict hq hs (edgeFace i))
  refine (V.isLevelMap hs).isUniversalArrow (isOperatorCategory_sectionsIndex hq a)
    ⟨(hp 1).obj_eq, (hp 1).isOperatorTuple⟩ ⟨(hp 0).obj_eq, (hp 0).isOperatorTuple⟩ fun b => ?_
  let A := P.values hq hs
  let g : partAtLevel (D ⋙ FactorisationOperad.toFinPtd) σ (Fin.zero_le 1) (le_refl 1) b ⟶
    PartValues.position 1 b := ⟨Fin.zero_le 1, le_rfl, le_rfl, positionMap_map_self _ _⟩
  have h := (P.isUniversalArrow_values_moveHom hq hs (le_refl 0) (Fin.zero_le 1) (le_refl 1) b
    fun x hx => isCoCartesianEdge_moveEdge_of_uniqueInputs hH (σ := σ ⋙ D)
      (fun p q hp hq => (hone b).unique hp hq) hs (hu b) x hx).comp (A.isUniversalArrow g rfl)
  rw [← A.functor.map_comp] at h
  exact h

end SatakeTheory.PlacedPoints

end
