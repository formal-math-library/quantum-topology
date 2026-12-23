import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.ExactTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.SectionTStructure
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# t-structures on limits of stable infinity-categories

If an infinity-category consists of the coCartesian sections of a family of stable
infinity-categories over a diagram, t-structures on the homotopy categories of the members that the
transports keep give one on its homotopy category, and objects are read and truncated member by
member.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_of_sections`: limits of diagrams.
-/

universe v u

open CategoryTheory SSet Simplicial Pretriangulated Triangulated CartesianMonoidalCategory
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : SSet.{u}} (hC : IsStableCategory C)

/-- A t-structure on the homotopy category is one on the stable infinity-category. -/
theorem isTStructure_of_stableHomotopy (t : TStructure (StableHomotopy hC)) :
    IsTStructure C {x | t.le 0 (hoObj x : hoFunctor.obj C)}
      {x | t.ge 0 (hoObj x : hoFunctor.obj C)} := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact isTStructure_of_homotopy (suspensionShiftIso hC) hC t fun _ => Iff.rfl

/-- A t-structure on a stable infinity-category is one on its homotopy category. -/
theorem exists_tStructure_stableHomotopy {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q) :
    ∃ t : TStructure (StableHomotopy hC), (∀ x, t.le 0 (hoObj x : hoFunctor.obj C) ↔ x ∈ P) ∧
      ∀ x, t.ge 0 (hoObj x : hoFunctor.obj C) ↔ x ∈ Q := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact h.exists_homotopy_tStructure (φ := suspensionShiftIso hC) fun _ => Iff.rfl

variable {I D : Type u} [Category.{0} I] [Category.{0} D] {G : I ⥤ D} {A : SSet.{u}}
  {q : A ⟶ nerve D} {E : I → SSet.{u}} (hE : ∀ i, IsStableCategory (E i))
  {V : ∀ i, E i ⟶ (fibre q (nerveEquiv.symm (G.obj i)) : SSet.{u})}
  (t : ∀ i, TStructure (StableHomotopy (hE i)))

/-- **The t-structure of a diagram of stable infinity-categories**, on the homotopy category of its
limit. -/
theorem exists_tStructure_of_sections [UnivLE.{v, u}] (hq : IsCoCartesianFibration q)
    (hV : ∀ i, IsEquivalence (V i))
    (hT : ∀ {i j : I} (f : i ⟶ j), ∃ T : E i ⟶ E j, SSet.PreservesSmallColimits.{v} T ∧
      Carries q (G.map f) (V i) (T ≫ V j) ∧
      (∀ M, (t i).le 0 M → (t j).le 0 ((StableHomotopy.map (hE i) (hE j) T).obj M)) ∧
      ∀ M, (t i).ge 0 M → (t j).ge 0 ((StableHomotopy.map (hE i) (hE j) T).obj M))
    {R : C ⟶ sectionsOver q (nerveMap G)} (hR : IsEquivalence R) {ρ : ∀ i, C ⟶ E i}
    (hρ : ∀ i, lift (SSet.const (nerveEquiv.symm i)) R ≫ familyOver q (nerveMap G) =
      ρ i ≫ V i ≫ (fibre q _).ι) (hρc : ∀ i, SSet.PreservesSmallColimits.{v} (ρ i)) :
    ∃ T : TStructure (StableHomotopy hC),
      (∀ n M, T.le n M ↔ ∀ i, (t i).le n ((StableHomotopy.map hC (hE i) (ρ i)).obj M)) ∧
      ∀ n M, T.ge n M ↔ ∀ i, (t i).ge n ((StableHomotopy.map hC (hE i) (ρ i)).obj M) := by
  have h := isTStructure_of_sections hq hV (fun i => isTStructure_of_stableHomotopy (hE i) (t i))
    (fun f => by
      obtain ⟨T, hT, hf, hP, hQ⟩ := hT f
      exact ⟨T, hT, hf, fun x hx => hP _ hx, fun x hx => hQ _ hx⟩) hR hρ
  obtain ⟨T, hP, hQ⟩ := exists_tStructure_stableHomotopy hC h
  choose _ _ using fun i => StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hE i) (hρc i)
  let F (i : I) := StableHomotopy.map hC (hE i) (ρ i)
  exact ⟨T, fun n M => (le_iff_le_zero T n M).trans ((hP (M⟦n⟧).as.as).trans
      (forall_congr' fun i => (le_map_iff (t i) (F i) n M).symm)),
    fun n M => (ge_iff_ge_zero T n M).trans ((hQ (M⟦n⟧).as.as).trans
      (forall_congr' fun i => (ge_map_iff (t i) (F i) n M).symm))⟩

end SatakeTheory.CoarseFunctor
