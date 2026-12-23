import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ValueFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EdgeUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StepComparison

/-!
# One unit for the map of a step

If at every state the surface of a relabelling, birth, death or saddle is a unit times what a
comparison makes of the formal one, these units are one, since only zero kills the value of the
formal surface followed by an edge; so every disoriented map of the step is a lift up to a unit.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_unit_of_states`;
* `ClarkMorrisonWalker.FormalComparison.exists_unit_relabel` and the same for a birth, a death and
  a saddle.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.FormalComparison

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram MovieStep
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G] {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {κ : FormalComparison G hD} {κ' : FormalComparison G hD'}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- A disoriented map on copies of states whose entries are units times those made of a formal map
is one unit times it, if only zero kills the values of the formal entries followed by edges. -/
theorem exists_unit_of_states (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    {c : Finset (Fin D.numCrossings) → Finset (Fin D'.numCrossings)} (hc : ∀ B, c B = B.image σ)
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    {φ₀ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    {x : ∀ B B', LinkHomology.StateHom R hD hD' B B'}
    (hφ₀ : ∀ r B B', chainEntry R hD hD' φ₀ r B B' = x (layerState B) (layerState B'))
    (hx : ∀ B B', B' ≠ c B → x B B' = 0)
    (hφ : ∀ B B', B' ≠ c B → mapEntry φ B B' = 0)
    (hheight : ∀ B, stateHeight D' (c B) = stateHeight D B)
    (hu : ∀ B, ∃ u : Rˣ,
      mapEntry φ B (c B) = (u : R) • κ.entry κ' (x B (c B)))
    (hnt : ∀ B a, a ∉ B → ∀ r : R, BarNatan.localValue R _ _ (r • (x B (c B) ≫
      edgeEntry R hD' (c B) (c (insert a B)))).1 = 0 → r = 0) :
    ∃ u : Rˣ, ∀ B, mapEntry φ B (c B) = (u : R) • κ.entry κ' (x B (c B)) := by
  obtain rfl := funext hc
  have hψ : ∀ B B', stateHeight D' B' = stateHeight D B →
      mapEntry (κ.lift κ' (h := h) (h' := h') φ₀) B B' = κ.entry κ' (x B B') := fun B B' hr =>
    (dif_pos hr).trans ((κ.lift_f_apply κ' φ₀ _ _ _).trans
      (congrArg (κ.entry κ') (hφ₀ _ ⟨B, rfl⟩ ⟨B', hr⟩)))
  have hψ₀ : ∀ B B', B' ≠ B.image σ →
      mapEntry (κ.lift κ' (h := h) (h' := h') φ₀) B B' = 0 := fun B B' hne => by
    by_cases hr : stateHeight D' B' = stateHeight D B
    · rw [hψ B B' hr, hx B B' hne, entry_zero]
    · exact mapEntry_eq_zero _ hr
  obtain ⟨u, hu₀⟩ := hu ∅
  refine ⟨u, fun B => ?_⟩
  rw [← hψ B _ (hheight B)]
  refine mapEntry_eq_smul_of_edges σ hφ hψ₀ (fun C => ?_) (fun C a ha r hr => hnt C a ha r ?_) ∅ u
    (by rw [hψ _ _ (hheight ∅)]; exact hu₀) B
  · rw [hψ C _ (hheight C)]
    exact hu C
  · rw [hψ C _ (hheight C)] at hr
    have e : κ.entry κ' (r • (x C (C.image σ) ≫
        edgeEntry R hD' (C.image σ) ((insert a C).image σ))) = 0 :=
      (κ.entry_smul κ' r _).trans ((congrArg (r • ·) ((κ.entry_comp κ' κ' _ _).trans
        (congrArg (κ.entry κ' (x C (C.image σ)) ≫ ·) (κ'.entry_edgeMatrix _ _)))).trans hr)
    refine BarNatan.IsValueFaithful.localValue_eq_zero (G := G) _
      ((cancel_mono (κ'.iso _).hom).1 ((cancel_epi (κ.iso C).inv).1 ?_))
    exact e.trans ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero).symm

/-- The units of a relabelling at the states are one. -/
theorem exists_unit_relabel (h2 : ∀ c : R, 2 * c = 0 → c = 0) (M : D.Relabelling D')
    (hu : ∀ B, ∃ u : Rˣ, disorientedRelabelEntry R ω M B (B.image M.crossing) =
      (u : R) • κ.entry κ' (relabelEntry R hD hD' M B (B.image M.crossing))) :
    ∃ u : Rˣ, ∀ B B', IsCopyState M.crossing B B' → disorientedRelabelEntry R ω M B B' =
      (u : R) • κ.entry κ' (relabelEntry R hD hD' M B B') := by
  obtain ⟨φ, hφ, -⟩ := exists_isDisorientedStepMap_relabel (ω := ω) M (isSquareZero R ω D)
    (isSquareZero R ω D')
  obtain ⟨φ₀, hφ₀⟩ := exists_isFormalStepMap_relabel R hD hD' M
  obtain ⟨u, hu'⟩ := exists_unit_of_states (κ := κ) (κ' := κ') M.crossing
    (fun B => rfl) (φ := φ) hφ₀
    (fun B B' hne => if_neg hne) (fun B B' hne => (hφ B B').trans (if_neg hne))
    (fun B => (isCarried_relabel M).stateHeight_image B)
    (fun B => (hu B).imp fun u hu => (hφ B _).trans hu) fun B a ha r hr => by
      simp only [relabelEntry, if_true] at hr
      replace hr := (congrArg (fun z : LinkHomology.StateHom R hD hD' B
          ((insert a B).image M.crossing) => BarNatan.localValue R _ _ z.1)
        ((congrArg (r • ·) (Linear.smul_comp _ _ _ _ _ _)).trans (smul_smul _ _ _))).symm.trans hr
      refine (IsUnit.mul_left_eq_zero (isUnit_one.neg.pow (inversionsOn M.crossing B))).1 ?_
      refine eq_zero_of_smul_pointSurface_comp_edgeEntry h2 ?_
        ((neg_nonpos.2 zero_le_one).trans (negativeDegree_relabel M B)) hr
      exact Finset.covBy_iff_exists_insert.2
        ⟨M.crossing a, by simp [ha], (Finset.image_insert _ _ _).symm⟩
  refine ⟨u, fun B B' e => ?_⟩
  subst e
  exact (hφ B _).symm.trans (hu' B)

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar} {κE : FormalComparison G hE}

/-- The units of a birth at the states are one. -/
theorem exists_unit_birth (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (hu : ∀ B : Finset (Fin D.numCrossings), ∃ u : Rˣ,
      sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B =
        (u : R) • κ.entry κE (birthEntry R hD hE B B)) :
    ∃ u : Rˣ, ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B =
        (u : R) • κ.entry κE (birthEntry R hD hE B B) := by
  obtain ⟨φ, hφ, -⟩ := exists_isDisorientedStepMap_birth (ω := ω) D (isSquareZero R ω D)
    (isSquareZero R ω D.addCircle)
  obtain ⟨φ₀, hφ₀⟩ := exists_birth (k := R) hD hE
  obtain ⟨u, hu'⟩ := exists_unit_of_states (κ := κ) (κ' := κE) (Equiv.refl _) (c := fun B => B)
    (fun B => Finset.image_id.symm) (φ := φ) hφ₀
    (fun B B' hne => if_neg hne)
    (fun B B' hne => (hφ B B').trans (if_neg fun e : B' = B.image _ =>
      hne (e.trans Finset.image_id)))
    (fun B => rfl)
    (fun B => (hu B).imp fun u hu => (hφ B B).trans hu) fun B a ha r hr => by
      simp only [birthEntry, if_true] at hr
      exact eq_zero_of_smul_pointSurface_comp_edgeEntry (D := D) (D' := D.addCircle)
        (hD := hD) (hD' := hE) h2 (Finset.covBy_insert ha)
        (R := fun p q => q = keptPoint D p)
        ((neg_nonpos.2 zero_le_one).trans (negativeDegree_birth B)) hr
  exact ⟨u, fun B => (hφ B B).symm.trans (hu' B)⟩

/-- The units of a death at the states are one. -/
theorem exists_unit_death (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (hu : ∀ B : Finset (Fin D.numCrossings), ∃ u : Rˣ,
      sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B =
        (u : R) • κE.entry κ (deathEntry R hD hE B B)) :
    ∃ u : Rˣ, ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B =
        (u : R) • κE.entry κ (deathEntry R hD hE B B) := by
  obtain ⟨φ, hφ, -⟩ := exists_isDisorientedStepMap_death (ω := ω) D
    (isSquareZero R ω D.addCircle) (isSquareZero R ω D)
  obtain ⟨φ₀, hφ₀⟩ := exists_death (k := R) hD hE
  obtain ⟨u, hu'⟩ := exists_unit_of_states (κ := κE) (κ' := κ) (Equiv.refl _) (c := fun B => B)
    (fun B => Finset.image_id.symm) (φ := φ) hφ₀
    (fun B B' hne => if_neg hne)
    (fun B B' hne => (hφ B B').trans (if_neg fun e : B' = B.image _ =>
      hne (e.trans Finset.image_id)))
    (fun B => rfl)
    (fun B => (hu B).imp fun u hu => (hφ B B).trans hu) fun B a ha r hr => by
      replace hr := (congrArg (fun z => BarNatan.localValue R _ _
        (r • (z ≫ edgeEntry R hD B (insert a B))).1)
        (if_pos rfl : deathEntry R hD hE B B = _)).symm.trans hr
      exact eq_zero_of_smul_pointSurface_comp_edgeEntry (D := D.addCircle) (D' := D)
        (hD := hE) (hD' := hD) h2 (Finset.covBy_insert ha)
        (R := fun p q => p = keptPoint D q)
        ((neg_nonpos.2 zero_le_one).trans (negativeDegree_death (D := D) (hD := hD)
          (hE := hE) B)) hr
  exact ⟨u, fun B => (hφ B B).symm.trans (hu' B)⟩

/-- The units of a saddle at the states are one. -/
theorem exists_unit_saddle (h2 : ∀ c : R, 2 * c = 0 → c = 0) (band : D.SaddleBand)
    {hS : (ofLinkDiagram (D.saddle band)).IsPlanar} {κS : FormalComparison G hS}
    (hu : ∀ B : Finset (Fin D.numCrossings), ∃ u : Rˣ,
      sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B =
        (u : R) • κ.entry κS (saddleEntry R hD band hS B B)) :
    ∃ u : Rˣ, ∀ B : Finset (Fin D.numCrossings),
      sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B =
        (u : R) • κ.entry κS (saddleEntry R hD band hS B B) := by
  obtain ⟨φ, hφ, -⟩ := exists_isDisorientedStepMap_saddle (ω := ω) band (isSquareZero R ω D)
    (isSquareZero R ω (D.saddle band))
  obtain ⟨φ₀, hφ₀⟩ := exists_saddle (k := R) D band hD hS
  obtain ⟨u, hu'⟩ := exists_unit_of_states (κ := κ) (κ' := κS) (Equiv.refl _) (c := fun B => B)
    (fun B => Finset.image_id.symm) (φ := φ) hφ₀
    (fun B B' hne => if_neg hne)
    (fun B B' hne => (hφ B B').trans (if_neg fun e : B' = B.image _ =>
      hne (e.trans Finset.image_id)))
    (fun B => rfl)
    (fun B => (hu B).imp fun u hu => (hφ B B).trans hu) fun B a ha r hr => by
      simp only [saddleEntry, if_true] at hr
      exact eq_zero_of_smul_pointSurface_comp_edgeEntry (D := D) (D' := D.saddle band)
        (hD := hD) (hD' := hS) h2 (Finset.covBy_insert ha)
        (negativeDegree_saddle band B) hr
  exact ⟨u, fun B => (hφ B B).symm.trans (hu' B)⟩

end Canon.ClarkMorrisonWalker.FormalComparison

end
