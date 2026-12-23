import Canon.Other.Proofs.Lemmas.KnotPolynomial.TaitGraph
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Differences of face potentials across the crossings

A potential gives a value to each shaded face; it is read on the slots as a function that is
constant on the circles round the shaded faces. Its differences across the crossings form a space
which, in a planar code, is the orthogonal complement of the space of the other shading for the
form weighted by the signs of the shading.
-/

noncomputable section

open Finset Module

namespace Canon

section Invariant

variable {α : Type*} (F : Type*) [Field F] (f g : α → α)

/-- The functions that are invariant under two maps. -/
def invariantFunctions : Submodule F (α → F) where
  carrier := {u | ∀ x, u (f x) = u x ∧ u (g x) = u x}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' hu hv x := by simp [hu x, hv x]
  smul_mem' r u hu x := by simp [hu x]

variable {F f g}

theorem invariantFunctions.eq_of_rel {u : α → F} (hu : u ∈ invariantFunctions F f g) {x y : α}
    (h : generatedSetoid f g x y) : u x = u y := by
  induction h with
  | rel a b r => rcases r with rfl | rfl; exacts [(hu a).1.symm, (hu a).2.symm]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem finrank_invariantFunctions [Finite α] :
    finrank F (invariantFunctions F f g) = Nat.card (Quotient (generatedSetoid f g)) := by
  have : Fintype (Quotient (generatedSetoid f g)) := Fintype.ofFinite _
  let L := LinearMap.funLeft F F (Quotient.mk (generatedSetoid f g))
  have hL : Function.Injective L :=
    LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective
  have hr : LinearMap.range L = invariantFunctions F f g := by
    refine le_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨v, rfl⟩ x
      exact ⟨congrArg v (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))),
        congrArg v (Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl))))⟩
    · exact ⟨Quotient.lift u fun _ _ h => invariantFunctions.eq_of_rel hu h, rfl⟩
  rw [← hr, LinearMap.finrank_range_of_inj hL, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end Invariant

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (F : Type*) [Field F]

/-- The difference of a function on the slots across the lower strand of each crossing. -/
def crossingDiff : (Fin D.numCrossings × Fin 4 → F) →ₗ[F] (Fin D.numCrossings → F) where
  toFun u c := u (c, 0) - u (c, 2)
  map_add' u v := funext fun c => by simp; ring
  map_smul' r u := funext fun c => by simp [mul_sub]

variable {D}

namespace Shading

variable (s : D.Shading)

/-- The potentials on the shaded faces, read on the slots. -/
def potentials : Submodule F (Fin D.numCrossings × Fin 4 → F) :=
  invariantFunctions F D.edge (D.smoothPartner (s.joiningState ∅))

/-- The differences across the crossings of the potentials on the shaded faces. -/
def faceDiffs : Submodule F (Fin D.numCrossings → F) :=
  (s.potentials F).map (D.crossingDiff F)

/-- The sign `1` at the crossings whose first corner is shaded and `-1` at the others. -/
def sign (c : Fin D.numCrossings) : F := if s.shaded (c, 0) then 1 else -1

variable {F} {s}

theorem sign_mul_self (c : Fin D.numCrossings) : s.sign F c * s.sign F c = 1 := by
  unfold sign; split_ifs <;> simp

theorem sign_swap (c : Fin D.numCrossings) : s.swap.sign F c = -s.sign F c := by
  unfold sign
  cases h : s.shaded (c, 0) <;> simp [swap, h]

/-- A potential agrees at the two slots beside each shaded corner. -/
theorem potentials.apply_corners {u : Fin D.numCrossings × Fin 4 → F} (hu : u ∈ s.potentials F)
    (c : Fin D.numCrossings) :
    if s.shaded (c, 0) then u (c, 3) = u (c, 0) ∧ u (c, 1) = u (c, 2)
      else u (c, 0) = u (c, 1) ∧ u (c, 2) = u (c, 3) := by
  have h := fun i => (hu (c, i)).2
  cases hc : s.shaded (c, 0)
  · have h1 := h 1
    have h3 := h 3
    simp [smoothPartner, joiningState, hc] at h1 h3
    simp [h1, h3]
  · have h0 := h 0
    have h2 := h 2
    simp [smoothPartner, joiningState, hc] at h0 h2
    simp [h0, h2]

theorem mem_potentials_of_corners {u : Fin D.numCrossings × Fin 4 → F}
    (he : ∀ x, u (D.edge x) = u x)
    (hc : ∀ c, if s.shaded (c, 0) then u (c, 3) = u (c, 0) ∧ u (c, 1) = u (c, 2)
      else u (c, 0) = u (c, 1) ∧ u (c, 2) = u (c, 3)) : u ∈ s.potentials F := by
  rintro ⟨c, i⟩
  refine ⟨he _, ?_⟩
  have h := hc c
  cases hs : s.shaded (c, 0) <;> simp [hs] at h <;> fin_cases i <;>
    simp [smoothPartner, joiningState, hs, h]

/-- A potential agrees on the two slots beside a shaded corner. -/
theorem potentials.apply_turn {u : Fin D.numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) {x : Fin D.numCrossings × Fin 4}
    (hx : s.shaded (D.turn x) = true) : u (D.turn x) = u x := by
  obtain ⟨c, i⟩ := x
  change u (c, i + 1) = u (c, i)
  change s.shaded (c, i + 1) = true at hx
  rw [shaded_eq_xor] at hx
  have h := potentials.apply_corners hu c
  cases hc : s.shaded (c, 0) <;> simp [hc] at h hx <;> fin_cases i <;> simp at hx ⊢ <;> simp [h]

/-- A potential is constant round each shaded face. -/
theorem potentials.eq_of_faceSetoid {u : Fin D.numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) {x y : Fin D.numCrossings × Fin 4}
    (h : D.faceSetoid x y) (hx : s.shaded x = true) : u x = u y := by
  let R : Setoid (Fin D.numCrossings × Fin 4) :=
    Setoid.ker fun z => (s.shaded z, if s.shaded z then u z else 0)
  have hle : D.faceSetoid ≤ R := by
    refine Setoid.eqvGen_le ?_
    rintro z w (rfl | rfl)
    · have hw : s.shaded (D.turn (D.edge z)) = s.shaded z := by
        rw [s.shaded_turn, s.shaded_edge, Bool.not_not]
      refine Prod.ext hw.symm ?_
      change (if _ then _ else _) = (if _ then _ else _)
      rw [hw]
      cases hz : s.shaded z
      · simp
      · simp [potentials.apply_turn hu (hw.trans hz), (hu z).1]
    · rfl
  have h' : (s.shaded x, if s.shaded x then u x else 0) =
      (s.shaded y, if s.shaded y then u y else 0) := hle h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  simpa [hx, (show s.shaded y = true from h1.symm.trans hx)] using h2

/-- The step of a function on the slots at a crossing, taken beside the shaded corner. -/
def crossingStep (s : D.Shading) (u : Fin D.numCrossings × Fin 4 → F) (c : Fin D.numCrossings) :
    F :=
  if s.shaded (c, 0) then u (c, 0) - u (c, 1) else u (c, 1) - u (c, 2)

theorem crossingStep_eq_crossingDiff {u : Fin D.numCrossings × Fin 4 → F}
    (hu : u ∈ s.potentials F) (c : Fin D.numCrossings) :
    s.crossingStep u c = D.crossingDiff F u c := by
  have h := potentials.apply_corners hu c
  unfold crossingStep crossingDiff
  cases hc : s.shaded (c, 0) <;> simp [hc] at h ⊢ <;> simp [h]

/-- The steps of a function with alternating sum zero at each crossing are orthogonal to the
differences of the potentials of the other shading. -/
theorem sum_sign_mul_crossingStep {u : Fin D.numCrossings × Fin 4 → F}
    (he : ∀ x, u (D.edge x) = u x) (hu : ∀ c, u (c, 0) + u (c, 2) = u (c, 1) + u (c, 3))
    {g : Fin D.numCrossings × Fin 4 → F} (hg : g ∈ s.swap.potentials F) :
    ∑ c, s.sign F c * s.crossingStep u c * D.crossingDiff F g c = 0 := by
  have key : ∀ c, s.sign F c * s.crossingStep u c * D.crossingDiff F g c =
      ∑ i, (if s.shaded (c, i) then u (c, i) * g (c, i) else -(u (c, i) * g (c, i))) := by
    intro c
    have h := potentials.apply_corners hg c
    simp only [Fin.sum_univ_four, shaded_eq_xor s c 1, shaded_eq_xor s c 2, shaded_eq_xor s c 3,
      crossingStep, sign]
    cases hc : s.shaded (c, 0) <;> simp [swap, hc, crossingDiff] at h ⊢
    · linear_combination g (c, 0) * hu c - u (c, 3) * h.1 - u (c, 1) * h.2
    · linear_combination -g (c, 2) * hu c - u (c, 1) * h.1 - u (c, 3) * h.2
  rw [Finset.sum_congr rfl fun c _ => key c, ← Fintype.sum_prod_type
    (f := fun x => if s.shaded x then u x * g x else -(u x * g x))]
  refine Finset.sum_involution (fun x _ => D.edge x) (fun x _ => ?_) (fun x _ _ => D.edge_ne x)
    (fun x _ => mem_univ _) fun x _ => D.edge_edge x
  rw [he, (hg x).1, s.shaded_edge]
  cases s.shaded x <;> simp

theorem sum_sign_mul_eq_zero {k l : Fin D.numCrossings → F} (hk : k ∈ s.faceDiffs F)
    (hl : l ∈ s.swap.faceDiffs F) : ∑ c, s.sign F c * k c * l c = 0 := by
  obtain ⟨u, hu, rfl⟩ := hk
  obtain ⟨g, hg, rfl⟩ := hl
  simp_rw [← crossingStep_eq_crossingDiff hu]
  refine sum_sign_mul_crossingStep (fun x => (hu x).1) (fun c => ?_) hg
  have h := potentials.apply_corners hu c
  cases hc : s.shaded (c, 0) <;> simp [hc] at h <;> simp [h, add_comm]

theorem mem_pieceFunctions {u : Fin D.numCrossings × Fin 4 → F} :
    u ∈ invariantFunctions F D.edge D.turn ↔
      u ∈ s.potentials F ∧ D.crossingDiff F u = 0 := by
  constructor
  · intro hu
    have h : ∀ c i, u (c, i) = u (c, 0) := fun c i =>
      invariantFunctions.eq_of_rel hu <| by
        have h1 : ∀ j, generatedSetoid D.edge D.turn (c, j) (c, j + 1) := fun j =>
          .rel _ _ (.inr rfl)
        fin_cases i
        · exact .refl _
        · exact .symm _ _ (h1 0)
        · exact .trans _ _ _ (.symm _ _ (h1 1)) (.symm _ _ (h1 0))
        · exact h1 3
    refine ⟨mem_potentials_of_corners (fun x => (hu x).1) fun c => ?_, funext fun c => ?_⟩
    · split_ifs <;> simp [h c 1, h c 2, h c 3]
    · simp [crossingDiff, h c 2]
  · rintro ⟨hu, hz⟩ ⟨c, i⟩
    refine ⟨(hu _).1, ?_⟩
    have h := potentials.apply_corners hu c
    have h0 : u (c, 0) = u (c, 2) := sub_eq_zero.1 (congrFun hz c)
    have h' : u (c, 0) = u (c, 1) ∧ u (c, 1) = u (c, 2) ∧ u (c, 2) = u (c, 3) := by
      cases hc : s.shaded (c, 0) <;> simp [hc] at h
      · exact ⟨h.1, h.1.symm.trans h0, h.2⟩
      · exact ⟨h0.trans h.2.symm, h.2, (h.1.trans h0).symm⟩
    fin_cases i <;> simp [turn, h'.1, h'.2.1, h'.2.2]

variable (s) in
theorem finrank_faceDiffs_add :
    finrank F (s.faceDiffs F) + Nat.card (Quotient (generatedSetoid D.edge D.turn)) =
      Nat.card (Quotient (D.stateSetoid (s.joiningState ∅))) := by
  set L := (D.crossingDiff F).comp (s.potentials F).subtype
  have hr : LinearMap.range L = s.faceDiffs F := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  have hk : (LinearMap.ker L).map (s.potentials F).subtype =
      invariantFunctions F D.edge D.turn := by
    ext u
    rw [mem_pieceFunctions (s := s)]
    exact ⟨fun ⟨⟨v, hv⟩, h, e⟩ => e ▸ ⟨hv, h⟩, fun ⟨hv, h⟩ => ⟨⟨u, hv⟩, h, rfl⟩⟩
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hr, show finrank F (s.potentials F) = _ from finrank_invariantFunctions,
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) (LinearMap.ker L)).finrank_eq,
    hk, finrank_invariantFunctions] at h
  exact h

variable (s) in
/-- The differences of the two shadings have complementary dimensions in a planar code. -/
theorem finrank_faceDiffs_add_swap (hD : D.IsPlanar) :
    finrank F (s.faceDiffs F) + finrank F (s.swap.faceDiffs F) = D.numCrossings := by
  classical
  have count : ∀ t : D.Shading, finrank F (t.faceDiffs F) + numClassesUnder D.edge D.turn =
      t.shadedFaces.card := fun t => by
    have h := t.finrank_faceDiffs_add (F := F)
    rw [numClassesUnder_eq_card_quotient D.edge.injective (turn_injective _), h]
    have h₂ := t.stateCircles_joiningState_empty
    rw [card_vertexSet, stateCircles_eq] at h₂
    omega
  have h₁ := count s
  have h₂ := count s.swap
  have h₃ := s.numFaces_eq
  unfold IsPlanar at hD
  omega

/-- The differences of one shading are those orthogonal to the differences of the other. -/
theorem mem_faceDiffs_iff (hD : D.IsPlanar) {k : Fin D.numCrossings → F} :
    k ∈ s.faceDiffs F ↔ ∀ l ∈ s.swap.faceDiffs F, ∑ c, s.sign F c * k c * l c = 0 := by
  refine ⟨fun hk l hl => sum_sign_mul_eq_zero hk hl, fun hk => ?_⟩
  let Φ : (Fin D.numCrossings → F) →ₗ[F] Dual F (Fin D.numCrossings → F) :=
    LinearMap.mk₂ F (fun k l => ∑ c, s.sign F c * k c * l c)
      (fun _ _ _ => by simp [mul_add, add_mul, sum_add_distrib])
      (fun r _ _ => by simp [mul_sum]; congr! 1; ring)
      (fun _ _ _ => by simp [mul_add, sum_add_distrib])
      (fun r _ _ => by simp [mul_sum]; congr! 1; ring)
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    funext c
    have h := LinearMap.congr_fun hv (Pi.single c (s.sign F c))
    have hs : s.sign F c ≠ 0 := fun e => by simpa [e] using s.sign_mul_self (F := F) c
    simp [Φ, Pi.single_apply, hs] at h
    exact h
  set A := (s.swap.faceDiffs F).dualAnnihilator.comap Φ
  have hle : s.faceDiffs F ≤ A := fun v hv =>
    Submodule.mem_dualAnnihilator _ |>.2 fun l hl => sum_sign_mul_eq_zero hv hl
  have hA : finrank F A ≤ finrank F (s.faceDiffs F) := by
    have h₁ : finrank F A ≤ finrank F (s.swap.faceDiffs F).dualAnnihilator :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (Φ.restrict fun _ hx => hx : A →ₗ[F] (s.swap.faceDiffs F).dualAnnihilator))
        fun x y h => Subtype.ext (LinearMap.ker_eq_bot.1 hΦ (congrArg Subtype.val h))
    have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq (s.swap.faceDiffs F)
    rw [finrank_fin_fun] at h₂
    have h₃ := s.finrank_faceDiffs_add_swap (F := F) hD
    omega
  rw [Submodule.eq_of_le_of_finrank_le hle hA]
  exact Submodule.mem_dualAnnihilator _ |>.2 hk

end Shading

end UnorientedDiagram

end Canon

end
