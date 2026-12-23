import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison

/-!
# Steps under the comparison with formal brackets

A relabelling, a birth, a death or a saddle has a disoriented map, and only that one, as soon as
its entries are one unit times those made of the formal ones: it is that unit times the lift.

## Main results

* `Canon.ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_of_entries`;
* `Canon.ClarkMorrisonWalker.FormalComparison.exists_stepMap_relabel` and the same for a birth, a
  death and a saddle.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

namespace FormalComparison

variable {κ : FormalComparison G hD} {κ' : FormalComparison G hD'}

/-- Entries that are one unit times those made of a formal map, and zero between different
heights, are those of a chain map, a lift up to that unit. -/
theorem exists_isLiftUpToUnit_of_entries
    {φ₀ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    {x : ∀ B B', LinkHomology.StateHom R hD hD' B B'}
    (hφ₀ : ∀ r B B', chainEntry R hD hD' φ₀ r B B' = x (layerState B) (layerState B')) (u : Rˣ)
    {d : ∀ B B', StateHom (D := D) (D' := D') R ω B B'}
    (hd : ∀ B B', stateHeight D' B' = stateHeight D B →
      d B B' = (u : R) • κ.entry κ' (x B B'))
    (hd₀ : ∀ B B', stateHeight D' B' ≠ stateHeight D B → d B B' = 0) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (∀ B B', mapEntry φ B B' = d B B') ∧ κ.IsLiftUpToUnit κ' φ₀ φ := by
  refine ⟨κ.lift κ' φ₀ ≫ scalarMap h' (u : R), fun B B' => ?_, u, ⟨Homotopy.refl _⟩⟩
  by_cases hr : stateHeight D' B' = stateHeight D B
  · rw [mapEntry_comp_scalarMap, hd B B' hr]
    refine congrArg ((u : R) • ·) ((dif_pos hr).trans ((κ.lift_f_apply κ' φ₀ _ _ _).trans ?_))
    exact congrArg (κ.entry κ') (hφ₀ _ ⟨B, rfl⟩ ⟨B', hr⟩)
  · rw [mapEntry_eq_zero _ hr, hd₀ B B' hr]

end FormalComparison

open MovieStep in
/-- A relabelling has a disoriented map, and every one is a lift up to a unit of a formal one. -/
theorem FormalComparison.exists_stepMap_relabel (κ : FormalComparison G hD)
    (κ' : FormalComparison G hD') (M : D.Relabelling D') (u : Rˣ)
    (hu : ∀ B B', IsCopyState M.crossing B B' → disorientedRelabelEntry R ω M B B' =
      (u : R) • κ.entry κ' (relabelEntry R hD hD' M B B')) :
    (∃ φ, (MovieStep.relabel M).IsDisorientedStepMap (h := h) (h' := h') φ) ∧
    ∀ φ, (MovieStep.relabel M).IsDisorientedStepMap (h := h) (h' := h') φ →
      ∃ φ₀, (MovieStep.relabel M).IsFormalStepMap R hD hD' φ₀ ∧
        κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_isFormalStepMap_relabel R hD hD' M
  obtain ⟨φ, hφ, hl⟩ := exists_isLiftUpToUnit_of_entries (κ := κ) (κ' := κ') (h := h) (h' := h')
    hφ₀ u (d := disorientedRelabelEntry R ω M) (fun B B' _ => by
      by_cases e : IsCopyState M.crossing B B'
      · exact hu B B' e
      · rw [disorientedRelabelEntry, if_neg e, relabelEntry, if_neg e, entry_zero, smul_zero])
    fun B B' hne => if_neg fun e => (by
      refine hne ?_
      simp only [stateHeight]
      rw [numNegative_eq_of_relabelling M, show B'.card = B.card by
        rw [e]; exact Finset.card_image_of_injective _ M.crossing.injective])
  exact ⟨⟨φ, hφ⟩, fun ψ hψ => ⟨φ₀, hφ₀,
    (hom_ext_mapEntry fun B B' => (hψ B B').trans (hφ B B').symm) ▸ hl⟩⟩

section Morse

open MovieStep

/-- A copy state along equal crossings is the state. -/
private theorem isCopyState_refl_iff {B B' : Finset (Fin D.numCrossings)} :
    IsCopyState (finCongr (rfl : D.numCrossings = D.numCrossings)) B B' ↔ B' = B := by
  simp [IsCopyState]

/-- A birth has a disoriented map, and every one is a lift up to a unit of a formal one. -/
theorem FormalComparison.exists_stepMap_birth (κ : FormalComparison G hD)
    {hD₁ : (ofLinkDiagram D.addCircle).IsPlanar} (κ' : FormalComparison G hD₁)
    {h₁ : IsSquareZero R ω D.addCircle} (u : Rˣ)
    (hu : ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B =
        (u : R) • κ.entry κ' (birthEntry R hD hD₁ B B)) :
    (∃ φ, (MovieStep.birth D).IsDisorientedStepMap (h := h) (h' := h₁) φ) ∧
    ∀ φ, (MovieStep.birth D).IsDisorientedStepMap (h := h) (h' := h₁) φ →
      ∃ φ₀, (MovieStep.birth D).IsFormalStepMap R hD hD₁ φ₀ ∧ κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_birth (k := R) hD hD₁
  obtain ⟨φ, hφ, hl⟩ := exists_isLiftUpToUnit_of_entries (κ := κ) (κ' := κ') (h := h) (h' := h₁)
    hφ₀ u (d := fun B B' => sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B')
    (fun B B' _ => by
      by_cases e : B' = B
      · subst e
        exact hu B'
      · refine (if_neg fun e' => e (isCopyState_refl_iff.1 e')).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => (u : R) • κ.entry κ' z)
          (if_neg e : birthEntry R hD _ B B' = 0)).symm
        exact ((congrArg ((u : R) • ·) (κ.entry_zero κ')).trans (smul_zero _)).symm)
    fun B B' hne => if_neg fun e => hne (by
      obtain rfl := isCopyState_refl_iff.1 e
      rfl)
  exact ⟨⟨φ, hφ⟩, fun ψ hψ => ⟨φ₀, hφ₀,
    (hom_ext_mapEntry fun B B' => (hψ B B').trans (hφ B B').symm) ▸ hl⟩⟩

/-- A death has a disoriented map, and every one is a lift up to a unit of a formal one. -/
theorem FormalComparison.exists_stepMap_death
    {hD₁ : (ofLinkDiagram D.addCircle).IsPlanar} (κ : FormalComparison G hD₁)
    (κ' : FormalComparison G hD) {h₁ : IsSquareZero R ω D.addCircle} (u : Rˣ)
    (hu : ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B =
        (u : R) • κ.entry κ' (deathEntry R hD hD₁ B B)) :
    (∃ φ, (MovieStep.death D).IsDisorientedStepMap (h := h₁) (h' := h) φ) ∧
    ∀ φ, (MovieStep.death D).IsDisorientedStepMap (h := h₁) (h' := h) φ →
      ∃ φ₀, (MovieStep.death D).IsFormalStepMap R hD₁ hD φ₀ ∧ κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_death (k := R) hD hD₁
  obtain ⟨φ, hφ, hl⟩ := exists_isLiftUpToUnit_of_entries (κ := κ) (κ' := κ') (h := h₁) (h' := h)
    hφ₀ u (d := fun B B' => sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B')
    (fun B B' _ => by
      by_cases e : B' = B
      · subst e
        exact hu B'
      · refine (if_neg fun e' => e (isCopyState_refl_iff.1 e')).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => (u : R) • κ.entry κ' z)
          (if_neg e : deathEntry R hD _ B B' = 0)).symm
        exact ((congrArg ((u : R) • ·) (κ.entry_zero κ')).trans (smul_zero _)).symm)
    fun B B' hne => if_neg fun e => hne (by
      obtain rfl := isCopyState_refl_iff.1 e
      rfl)
  exact ⟨⟨φ, hφ⟩, fun ψ hψ => ⟨φ₀, hφ₀,
    (hom_ext_mapEntry fun B B' => (hψ B B').trans (hφ B B').symm) ▸ hl⟩⟩

/-- A saddle has a disoriented map, and every one is a lift up to a unit of a formal one. -/
theorem FormalComparison.exists_stepMap_saddle (κ : FormalComparison G hD) (band : D.SaddleBand)
    {hD₁ : (ofLinkDiagram (D.saddle band)).IsPlanar} (κ' : FormalComparison G hD₁)
    {h₁ : IsSquareZero R ω (D.saddle band)} (u : Rˣ)
    (hu : ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B =
        (u : R) • κ.entry κ' (saddleEntry R hD band hD₁ B B)) :
    (∃ φ, (MovieStep.saddle D band).IsDisorientedStepMap (h := h) (h' := h₁) φ) ∧
    ∀ φ, (MovieStep.saddle D band).IsDisorientedStepMap (h := h) (h' := h₁) φ →
      ∃ φ₀, (MovieStep.saddle D band).IsFormalStepMap R hD hD₁ φ₀ ∧
        κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_saddle (k := R) D band hD hD₁
  obtain ⟨φ, hφ, hl⟩ := exists_isLiftUpToUnit_of_entries (κ := κ) (κ' := κ') (h := h) (h' := h₁)
    hφ₀ u
    (d := fun B B' => sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B')
    (fun B B' _ => by
      by_cases e : B' = B
      · subst e
        exact hu B'
      · refine (if_neg fun e' => e (isCopyState_refl_iff.1 e')).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => (u : R) • κ.entry κ' z)
          (if_neg e : saddleEntry R hD band _ B B' = 0)).symm
        exact ((congrArg ((u : R) • ·) (κ.entry_zero κ')).trans (smul_zero _)).symm)
    fun B B' hne => if_neg fun e => hne (by
      obtain rfl := isCopyState_refl_iff.1 e
      rfl)
  exact ⟨⟨φ, hφ⟩, fun ψ hψ => ⟨φ₀, hφ₀,
    (hom_ext_mapEntry fun B B' => (hψ B B').trans (hφ B B').symm) ▸ hl⟩⟩

end Morse

end Canon.ClarkMorrisonWalker
