/-
In genus zero isomorphisms of Floer groups over the integers reduce to moves.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedMoves
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram

/-!
# Reduction modulo two in genus zero

A hat complex with at most one generator and no differentials has at most one nonzero class modulo
two, and a class over the integers reduces to zero exactly when it is the double of a class.  So all
isomorphisms between such complexes carry reductions to reductions.

## Main result

* `RefinedNotions.OpenBookClass.reducesToMoves_of_genus_eq_zero`: diagrams of genus zero.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set StatementNotions
open FurtherProofs.ContactClass
open ContactCurves.CobordismReduction HeegaardFloer.PolynomialHomology
open scoped Manifold Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

section Point

variable {G G' : Type*} {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ℤ}
  {c₂' : G' → G' → ℤ → ZMod 2}

/-- The double of a hat class reduces to zero. -/
theorem isModTwoReduction_add_self (b : levelHomology c Flavour.hat.levels) :
    IsModTwoReduction (b + b) (0 : levelHomology c₂ Flavour.hat.levels) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine ⟨v + v, 0, rfl, Finsupp.ext fun p => ?_, rfl⟩
  simp [CharTwo.add_self_eq_zero]

/-- Without differentials a hat class that reduces to zero is the double of a class. -/
theorem exists_eq_add_self_of_isModTwoReduction (h₀ : ∀ x y n, c x y n = 0)
    (h₂ : ∀ x y n, c₂ x y n = 0) {a : levelHomology c Flavour.hat.levels}
    (ha : IsModTwoReduction a (0 : levelHomology c₂ Flavour.hat.levels)) : ∃ b, a = b + b := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, h0⟩ := ha
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  obtain rfl : w = mapTwo _ v := hvw
  have hd : levelDifferential c Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, h₀]
  have hd₂ : levelDifferential c₂ Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, h₂]
  have h1 : mapTwo _ v = 0 := by
    have := (cycleClass_eq_zero (commute_lowerLevel_hat c₂)
      (hv := (mem_stableCycles (commute_lowerLevel_hat c₂)).1 hw)).1 h0
    rwa [hd₂, LinearMap.range_zero, Submodule.mem_bot] at this
  obtain ⟨t, rfl⟩ := exists_eq_two_smul h1
  have ht : levelDifferential c Flavour.hat.levels t = 0 := by rw [hd, LinearMap.zero_apply]
  exact ⟨cycleClass (commute_lowerLevel_hat c) t ht, congrArg Submodule.Quotient.mk
    (Subtype.ext ((congrArg _ (two_smul ℤ t)).trans (map_add _ t t)))⟩

/-- With at most one generator there is at most one nonzero hat class modulo two. -/
theorem eq_of_ne_zero_of_subsingleton [Subsingleton G] {a b : levelHomology c₂ Flavour.hat.levels}
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  have h := commute_lowerLevel_hat c₂
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
  obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h b
  have : Subsingleton (G × Flavour.hat.levels) := by
    have : Subsingleton Flavour.hat.levels := ⟨fun i j => Subtype.ext (i.2.trans j.2.symm)⟩
    infer_instance
  have key : ∀ {v : G × Flavour.hat.levels →₀ ZMod 2} {hv}, cycleClass h v hv ≠ 0 →
      ∀ p, v p ≠ 0 := fun {v hv} hne p hp => hne ((cycleClass_eq_zero h).2
    ((Finsupp.ext fun q => Subsingleton.elim p q ▸ hp : v = 0) ▸ zero_mem _))
  obtain rfl : v = w := Finsupp.ext fun p =>
    (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ (key ha p) (key hb p)
  rfl

/-- **With at most one generator** and no differentials isomorphisms carry reductions to
reductions. -/
theorem isModTwoReduction_of_subsingleton [Finite G] [Subsingleton G'] (h₀ : ∀ x y n, c x y n = 0)
    (h₂ : ∀ x y n, c₂ x y n = 0) (h₀' : ∀ x y n, c' x y n = 0) (h₂' : ∀ x y n, c₂' x y n = 0)
    (e : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels)
    (m : levelHomology c₂ Flavour.hat.levels ≃ₗ[(ZMod 2)[X]] levelHomology c₂' Flavour.hat.levels)
    {a : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (h : IsModTwoReduction a g) : IsModTwoReduction (e a) (m g) := by
  have key := existsUnique_isModTwoReduction_hat (c := c) (c₂ := c₂) fun x y n => by simp [h₀, h₂]
  have key' := existsUnique_isModTwoReduction_hat (c := c') (c₂ := c₂') fun x y n => by
    simp [h₀', h₂']
  obtain ⟨g', hg', -⟩ := key' (e a)
  have h0 : g = 0 ↔ g' = 0 := by
    constructor
    · rintro rfl
      obtain ⟨b, rfl⟩ := exists_eq_add_self_of_isModTwoReduction h₀ h₂ h
      exact (key' _).unique hg' (map_add e b b ▸ isModTwoReduction_add_self (e b))
    · rintro rfl
      obtain ⟨b, hb⟩ := exists_eq_add_self_of_isModTwoReduction h₀' h₂' hg'
      obtain rfl : a = e.symm b + e.symm b := by rw [← map_add, ← hb, e.symm_apply_apply]
      exact (key _).unique h (isModTwoReduction_add_self _)
  have h1 : m g = g' := by
    by_cases h : g = 0
    · rw [h0.1 h, h, map_zero]
    · exact eq_of_ne_zero_of_subsingleton (m.map_ne_zero_iff.2 h) (mt h0.2 h)
  exact h1 ▸ hg'

end Point

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- **In genus zero** all isomorphisms reduce to moves. -/
theorem reducesToMoves_of_genus_eq_zero (hn : n.diagram.genus = 0) (hn' : n'.diagram.genus = 0)
    (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') : ReducesToMoves e := by
  have := subsingleton_spinGenerators (s := s) hn'
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨m, hm⟩ := exists_isMovesMap n n'
  refine ⟨m, hm, fun a g hg => isModTwoReduction_of_subsingleton (G := n.diagram.spinGenerators s)
    (G' := n'.diagram.spinGenerators s) ?_ ?_ ?_ ?_ e m hg⟩
  exacts [fun x y k => (count_eq_zero_of_genus (or := o) (J := n.path) hn x.1 y.1 k).1,
    fun x y k => (count_eq_zero_of_genus (or := o) (J := n.path) hn x.1 y.1 k).2,
    fun x y k => (count_eq_zero_of_genus (or := o') (J := n'.path) hn' x.1 y.1 k).1,
    fun x y k => (count_eq_zero_of_genus (or := o') (J := n'.path) hn' x.1 y.1 k).2]

end RefinedNotions.OpenBookClass
