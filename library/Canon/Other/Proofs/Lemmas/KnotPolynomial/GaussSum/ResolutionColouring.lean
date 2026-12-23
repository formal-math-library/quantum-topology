import Canon.Other.Proofs.Lemmas.Knot.FoxColouring
import Canon.Other.Proofs.Lemmas.Knot.Crossing.Differences
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum

/-!
# Colourings of resolved diagrams

A colouring of a resolution gives one colour to the two ends of an edge, passes smoothed arcs
unchanged and obeys Fox's rule at the straight crossings, a pattern telling which passage is
lower. Its steps at the crossings are pairs of differences of potentials of the two shadings, and
two colourings with the same steps differ by a constant on each piece.
-/

noncomputable section

open Finset Module

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} (F : Type*) [Field F]

/-- The relation between the steps `u₀ - u₁` and `u₁ - u₂` at a crossing: the first vanishes at
the first smoothing, the second at the other, and at a straight crossing they are equal when the
slots `1` and `3` are upper and opposite otherwise. -/
def stepRelation (j : Fin 3) (b : Bool) (A B : F) : F :=
  ![A, B, if b then A + B else A - B] j

variable {F} in
theorem stepRelation_add (j : Fin 3) (b : Bool) (A A' B B' : F) :
    stepRelation F j b (A + A') (B + B') = stepRelation F j b A B + stepRelation F j b A' B' := by
  fin_cases j <;> cases b <;> simp [stepRelation] <;> ring

variable {F} in
theorem stepRelation_mul (j : Fin 3) (b : Bool) (r A B : F) :
    stepRelation F j b (r * A) (r * B) = r * stepRelation F j b A B := by
  fin_cases j <;> cases b <;> simp [stepRelation] <;> ring

variable {F} in
theorem stepRelation_zero (j : Fin 3) (b : Bool) : stepRelation F j b 0 0 = 0 := by
  fin_cases j <;> cases b <;> simp [stepRelation]

variable (D)

/-- The colourings of a resolution, the slots `1` and `3` being lower where `o` holds. -/
def stateColourings (π : Fin D.numCrossings → Fin 3) (o : Fin D.numCrossings → Bool) :
    Submodule F (Fin D.numCrossings × Fin 4 → F) where
  carrier := {u | (∀ x, u (D.edge x) = u x) ∧
    ∀ c, u (c, 0) + u (c, 2) = u (c, 1) + u (c, 3) ∧
      stepRelation F (π c) (o c) (u (c, 0) - u (c, 1)) (u (c, 1) - u (c, 2)) = 0}
  zero_mem' := ⟨fun _ => rfl, fun c => by simp [stepRelation_zero]⟩
  add_mem' := fun {u v} hu hv => ⟨fun x => by simp [hu.1 x, hv.1 x], fun c => by
    simp only [Pi.add_apply, add_sub_add_comm, stepRelation_add, (hu.2 c).2, (hv.2 c).2, add_zero,
      and_true]
    linear_combination (hu.2 c).1 + (hv.2 c).1⟩
  smul_mem' := fun r u hu => ⟨fun x => by simp [hu.1 x], fun c => by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, stepRelation_mul, (hu.2 c).2, mul_zero,
      and_true]
    linear_combination r * (hu.2 c).1⟩

variable {D F}

namespace Shading

variable (F) (s : D.Shading)

/-- The pairs of differences of potentials of the two shadings that obey the relations of a
resolution. -/
def stepPairs (π : Fin D.numCrossings → Fin 3) (o : Fin D.numCrossings → Bool) :
    Submodule F ((Fin D.numCrossings → F) × (Fin D.numCrossings → F)) where
  carrier := {p | p.1 ∈ s.faceDiffs F ∧ p.2 ∈ s.swap.faceDiffs F ∧ ∀ c,
    stepRelation F (π c) (o c) (if s.shaded (c, 0) then p.1 c else p.2 c)
      (if s.shaded (c, 0) then p.2 c else p.1 c) = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, fun c => by simp [stepRelation_zero]⟩
  add_mem' := fun {p q} hp hq => ⟨add_mem hp.1 hq.1, add_mem hp.2.1 hq.2.1, fun c => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← ite_add_ite, stepRelation_add,
      hp.2.2 c, hq.2.2 c, add_zero]⟩
  smul_mem' := fun r p hp => ⟨Submodule.smul_mem _ r hp.1, Submodule.smul_mem _ r hp.2.1,
    fun c => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_ite,
        stepRelation_mul, hp.2.2 c, mul_zero]⟩

variable {F} {s}

/-- The steps of a colouring that is the sum of potentials of the two shadings. -/
theorem step_add {h g : Fin D.numCrossings × Fin 4 → F} (hh : h ∈ s.potentials F)
    (hg : g ∈ s.swap.potentials F) (c : Fin D.numCrossings) :
    ((h + g) (c, 0) + (h + g) (c, 2) = (h + g) (c, 1) + (h + g) (c, 3)) ∧
      s.crossingStep (h + g) c = D.crossingDiff F h c ∧
      s.swap.crossingStep (h + g) c = D.crossingDiff F g c := by
  have a := potentials.apply_corners hh c
  have b := potentials.apply_corners hg c
  cases hc : s.shaded (c, 0) <;> simp [hc, swap] at a b <;>
    simp [crossingStep, crossingDiff, swap, hc, a, b] <;> ring

variable (F s) in
/-- A colouring is determined up to constants on the pieces by its steps, which are the pairs of
differences that obey the relations. -/
theorem finrank_stateColourings (hD : D.IsPlanar) (π : Fin D.numCrossings → Fin 3)
    (o : Fin D.numCrossings → Bool) :
    finrank F (D.stateColourings F π o) =
      finrank F (s.stepPairs F π o) + numClassesUnder D.edge D.turn := by
  let U := D.stateColourings F π o
  let L : U →ₗ[F] (Fin D.numCrossings → F) × (Fin D.numCrossings → F) :=
    { toFun := fun u => (s.crossingStep u.1, s.swap.crossingStep u.1)
      map_add' := fun u v => by
        ext c <;> simp only [crossingStep, Submodule.coe_add, Pi.add_apply, Prod.mk_add_mk] <;>
          split_ifs <;> ring
      map_smul' := fun r u => by
        ext c <;> simp only [crossingStep, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Prod.smul_mk] <;> split_ifs <;> ring }
  have hswap : ∀ c, s.swap.shaded (c, 0) = !s.shaded (c, 0) := fun c => rfl
  have hsw : ∀ g, g ∈ s.potentials F → g ∈ s.swap.swap.potentials F := fun g hg => by
    rwa [swap_swap]
  have hr : LinearMap.range L = s.stepPairs F π o := by
    refine le_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      refine ⟨(mem_faceDiffs_iff hD).2 fun l hl => ?_, (mem_faceDiffs_iff hD).2 fun l hl => ?_,
        fun c => ?_⟩
      · obtain ⟨g, hg, rfl⟩ := hl
        exact sum_sign_mul_crossingStep hu.1 (fun c => (hu.2 c).1) hg
      · obtain ⟨g, hg, rfl⟩ := hl
        exact sum_sign_mul_crossingStep hu.1 (fun c => (hu.2 c).1) hg
      · have h := (hu.2 c).2
        cases hc : s.shaded (c, 0) <;> simpa [L, crossingStep, hswap, hc] using h
    · obtain ⟨⟨h, hh, e₁⟩, ⟨g, hg, e₂⟩, hrel⟩ := hp
      have key := step_add hh hg
      refine ⟨⟨h + g, fun x => by simp [(hh x).1, (hg x).1], fun c => ⟨(key c).1, ?_⟩⟩, ?_⟩
      · have h' := hrel c
        rw [← e₁, ← e₂, ← (key c).2.1, ← (key c).2.2] at h'
        cases hc : s.shaded (c, 0) <;> simpa [crossingStep, hswap, hc] using h'
      · exact Prod.ext (funext fun c => (key c).2.1.trans (congrFun e₁ c))
          (funext fun c => (key c).2.2.trans (congrFun e₂ c))
  have hk : (LinearMap.ker L).map U.subtype = invariantFunctions F D.edge D.turn := by
    ext u
    constructor
    · rintro ⟨⟨v, hv⟩, hz, rfl⟩ ⟨c, i⟩
      refine ⟨hv.1 _, ?_⟩
      show v (c, i + 1) = v (c, i)
      have h1 := congrFun (congrArg Prod.fst hz) c
      have h2 := congrFun (congrArg Prod.snd hz) c
      have h3 := (hv.2 c).1
      simp only [L, crossingStep, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply, hswap] at h1 h2
      have hA : v (c, 0) = v (c, 1) := by
        cases hc : s.shaded (c, 0) <;> simp [hc] at h1 h2 <;>
          first | linear_combination h1 | linear_combination h2
      have hB : v (c, 1) = v (c, 2) := by
        cases hc : s.shaded (c, 0) <;> simp [hc] at h1 h2 <;>
          first | linear_combination h1 | linear_combination h2
      have hC : v (c, 2) = v (c, 3) := by linear_combination h3 - hA
      fin_cases i <;> simp [hA, hB, hC]
    · intro hu
      have h : ∀ c i, u (c, i + 1) = u (c, i) := fun c i => (hu (c, i)).2
      have h1 : ∀ c, u (c, 1) = u (c, 0) := fun c => h c 0
      have h2 : ∀ c, u (c, 2) = u (c, 0) := fun c => (h c 1).trans (h1 c)
      have h3 : ∀ c, u (c, 3) = u (c, 0) := fun c => (h c 2).trans (h2 c)
      refine ⟨⟨u, fun x => (hu x).1, fun c => ⟨by rw [h1, h2, h3], ?_⟩⟩, ?_, rfl⟩
      · rw [h1, h2]
        generalize π c = j
        fin_cases j <;> cases o c <;> simp [stepRelation]
      · refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
          simp [L, crossingStep, h1, h2]
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hr, (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _)
    (LinearMap.ker L)).finrank_eq, hk, finrank_invariantFunctions] at h
  rw [numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _), h]

end Shading

/-- Without straight crossings a colouring is a colour on each circle. -/
theorem stateColourings_eq_invariantFunctions {π : Fin D.numCrossings → Fin 3}
    (hπ : ∀ c, π c ≠ 2) (o : Fin D.numCrossings → Bool) :
    D.stateColourings F π o = invariantFunctions F D.edge (D.resolve π) := by
  ext u
  constructor
  · rintro hu ⟨c, i⟩
    refine ⟨hu.1 _, ?_⟩
    obtain ⟨a, b⟩ := hu.2 c
    have := hπ c
    simp only [resolve]
    generalize π c = j at this b ⊢
    fin_cases j <;> simp_all [stepRelation, pairing] <;> fin_cases i <;> simp <;>
      first | linear_combination b | linear_combination -b | linear_combination a - b |
        linear_combination b - a | linear_combination a + b | linear_combination -a - b
  · intro hu
    refine ⟨fun x => (hu x).1, fun c => ?_⟩
    have h0 := (hu (c, 0)).2
    have h1 := (hu (c, 1)).2
    have h2 := (hu (c, 2)).2
    have := hπ c
    simp only [resolve] at h0 h1 h2
    generalize π c = j at this h0 h1 h2 ⊢
    fin_cases j <;> simp_all [stepRelation, pairing] <;> ring

/-- The colourings of the straight resolution are the Fox colourings. -/
theorem mem_stateColourings_two_iff {p : ℕ} [Fact p.Prime]
    {u : Fin D.numCrossings × Fin 4 → ZMod p} :
    u ∈ D.stateColourings (ZMod p) (fun _ => 2) (fun _ => false) ↔ D.IsCrossingColouring p u := by
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun c => ?_, fun c => ?_⟩ <;>
    · obtain ⟨a, b⟩ := h c
      simp [stepRelation] at b
      first | linear_combination -b | linear_combination a - b
  · rintro ⟨he, h13, h2⟩
    exact ⟨he, fun c => ⟨by linear_combination -h2 c + h13 c, by
      simp [stepRelation]; linear_combination -h2 c⟩⟩

end Canon.UnorientedDiagram
