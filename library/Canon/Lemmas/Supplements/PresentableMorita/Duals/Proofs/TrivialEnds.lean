import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyDiagrams
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.CoCartesianLegs

/-!
# Diagrams of an interval that are trivial at the ends

A diagram of an interval that is trivial at both ends, so that it sends the edges there to
coCartesian ones, sends all edges to coCartesian ones: this is seen at the letters.

## Main results

* `Supplements.isCoCartesianEdge_of_ends`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open FieldTheoryResults.DefectTriple.NonAbsorbing (isCoCartesianEdge_of_rho isCoCartesianEdge_into_zero)

noncomputable section

namespace Supplements

/-- The words in the interval, and the edges between them. -/
abbrev IntervalWord : Type u :=
  (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ

/-- The word of a map to the interval. -/
abbrev wordOf {J : DeltaN.{u} 1} (α : J ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) : IntervalWord.{u} :=
  op (Over.mk α)

/-- The identity is the initial word. -/
abbrev isInitialWord : IsInitial (wordOf.{u} (𝟙 _)) :=
  initialOpOfTerminal Over.mkIdTerminal

/-- A map of the interval to itself is the identity or constant. -/
theorem interval_hom_cases (b : ⦋1⦌ ⟶ ⦋1⦌) :
    b = 𝟙 _ ∨ ∃ i : Fin 2, b = SimplexCategory.σ 0 ≫ SimplexCategory.δ i := by
  have key : ∀ x y : Fin 2, x ≤ y → (x = 0 ∧ y = 1) ∨ ∃ i : Fin 2, x = i.succAbove 0 ∧
      y = i.succAbove 0 := by decide
  obtain h | ⟨i, h₀, h₁⟩ := key _ _ (b.toOrderHom.monotone (Fin.zero_le 1))
  · left
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    fin_cases x
    exacts [h.1, h.2]
  · refine Or.inr ⟨i, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))⟩
    fin_cases x
    exacts [h₀, h₁]

section Ends

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)
  {D : nerve IntervalWord.{u} ⟶ V}

/-- The value of a diagram of words at an arrow. -/
abbrev wordEdge (D : nerve IntervalWord.{u} ⟶ V) {X Y : IntervalWord.{u}} (a : X ⟶ Y) : V _⦋1⦌ :=
  D.app (op ⦋1⦌) (ComposableArrows.mk₁ a)

include hq

/-- Composites of coCartesian values. -/
theorem isCoCartesianEdge_wordEdge_comp {X Y Z : IntervalWord.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    (ha : IsCoCartesianEdge q (wordEdge D a)) (hb : IsCoCartesianEdge q (wordEdge D b)) :
    IsCoCartesianEdge q (wordEdge D (a ≫ b)) := by
  let t := ((nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl).some.map D
  have h := Straightening.isCoCartesianEdge_long hq.isCoCartesianFibration t.simplex
    (t.d₂.symm ▸ ha) (t.d₀.symm ▸ hb)
  exact (congrArg (IsCoCartesianEdge q) t.d₁).mp h

/-- Second factors of coCartesian values. -/
theorem isCoCartesianEdge_wordEdge_second {X Y Z : IntervalWord.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    (ha : IsCoCartesianEdge q (wordEdge D a)) (hb : IsCoCartesianEdge q (wordEdge D (a ≫ b))) :
    IsCoCartesianEdge q (wordEdge D b) := by
  let t := ((nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl).some.map D
  have h := Straightening.isCoCartesianEdge_second hq.isCoCartesianFibration t.simplex
    (t.d₂.symm ▸ ha) (t.d₁.symm ▸ hb)
  exact (congrArg (IsCoCartesianEdge q) t.d₀).mp h

variable (hD : D ≫ q = NDelta.overProj.{u} _ ≫ NDelta.cut.{u} 1)
  (hi : ∀ e : (nerve IntervalWord.{u}) _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
    IsCoCartesianEdge q (D.app _ e))
  (hx : ∀ (i : Fin 2) e, IsCoCartesianEdge q
    (((NDelta.overFunctor.{u} 1).map (fun _ => SimplexCategory.δ i) ≫ D).app (op ⦋1⦌) e))

include hD hx in
/-- The edges to the letters are coCartesian. -/
theorem isCoCartesianEdge_letter (β : DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌)
    (a : wordOf.{u} (𝟙 _) ⟶ wordOf β) : IsCoCartesianEdge q (wordEdge D a) := by
  obtain ⟨b, rfl⟩ : ∃ b : ⦋1⦌ ⟶ ⦋1⦌, β = fun _ => b :=
    ⟨β 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  obtain rfl | ⟨i, rfl⟩ := interval_hom_cases b
  · obtain rfl : a = 𝟙 _ := isInitialWord.hom_ext _ _
    have h : wordEdge D (𝟙 (wordOf.{u} (𝟙 _))) =
        V.σ 0 (D.app (op ⦋0⦌) (nerveEquiv.symm (wordOf.{u} (𝟙 _)))) :=
      (congrArg (D.app (op ⦋1⦌)) (congrArg SSet.Edge.edge (nerve.edgeMk_id _))).trans
        (SSet.σ_naturality_apply D 0 _)
    exact h ▸ Straightening.isCoCartesianEdge_degenerateEdge hq.isCoCartesianFibration _
  · let s : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) :=
      Over.mk (Y := DeltaN.of fun _ => ⦋1⦌) fun _ => SimplexCategory.σ 0
    let g : op (Over.mk (𝟙 (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌))) ⟶ op s :=
      (Over.homMk (U := s) s.hom (Category.comp_id _)).op
    let F := (Over.map ((DeltaN.lift.{u} 1).map fun _ : Fin 1 => SimplexCategory.δ i)).op
    obtain rfl : a = isInitialWord.to (F.obj (op (Over.mk (𝟙 _)))) ≫ F.map g :=
      isInitialWord.hom_ext _ _
    refine isCoCartesianEdge_wordEdge_comp hq ?_ ?_
    · refine isCoCartesianEdge_into_zero hq _ ?_
      refine (congrArg (q.app (op ⦋0⦌)) (SSet.δ_naturality_apply D 0 _).symm).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hD (op ⦋0⦌)) _).trans ?_)
      exact ComposableArrows.ext₀ rfl
    · exact (congrArg (fun e => IsCoCartesianEdge q (D.app (op ⦋1⦌) e))
        (nerveMap_app_mk₁ F g)).mp (hx i (ComposableArrows.mk₁ g))

include hD hi hx in
/-- **A diagram that is trivial at both ends is trivial.** -/
theorem isCoCartesianEdge_of_ends (e : (nerve IntervalWord.{u}) _⦋1⦌) :
    IsCoCartesianEdge q (D.app _ e) := by
  have h₀ (X : IntervalWord.{u}) : IsCoCartesianEdge q (wordEdge D (isInitialWord.to X)) := by
    let I : Fin 1 → SimplexCategory := X.unop.left.shape
    refine isCoCartesianEdge_of_rho hq ((nerve.edgeMk (isInitialWord.to X)).map D)
      (n := DeltaN.numCells I) ?_ fun i => ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hD (op ⦋0⦌)) _).trans
        (ComposableArrows.ext₀ rfl)
    let c := (DeltaN.cellEquiv I).symm i
    let g : X ⟶ wordOf (DeltaN.cellHom.{u} I c ≫ X.unop.hom) :=
      (Over.homMk (DeltaN.cellHom.{u} I c) rfl).op
    have hg : (NDelta.overProj.{u} _).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        (NDelta.cellEdge.{u} I c).edge := nerveMap_app_mk₁ _ _
    refine ⟨_, (nerve.edgeMk g).map D, (nerve.edgeMk (isInitialWord.to X ≫ g)).map D,
      hi _ (hg.symm ▸ NDelta.isInertEdge_cellEdge I c), ?_,
      ⟨((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.map D⟩,
      isCoCartesianEdge_letter hq hD hx _ _⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hD (op ⦋1⦌))
      (ComposableArrows.mk₁ g)).trans ((congrArg ((NDelta.cut.{u} 1).app (op ⦋1⦌)) hg).trans
        ((NDelta.cut_cellEdge_edge I c).trans ?_))
    rw [Equiv.apply_symm_apply]
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_wordEdge_second hq (h₀ X)
    ((isInitialWord.hom_ext (isInitialWord.to Y) (isInitialWord.to X ≫ f)) ▸ h₀ Y)

end Ends

end Supplements

end
