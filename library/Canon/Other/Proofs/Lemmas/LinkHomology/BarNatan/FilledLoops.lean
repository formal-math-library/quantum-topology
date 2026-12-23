import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HoleGenus
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramFilling

/-!
# Paths and loops of a filled arc diagram on its marked points

The paths and loops that smoothings in the holes form with the arcs, seen on the marked points of
the diagram, and a colouring of the marked points that every arc and every such filling reverses.
-/

namespace Canon.ArcCode

open Sum BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) (S : ∀ i, Smoothing (k i))

/-- Follow the arcs of the smoothings in the holes. -/
def holePartner : Equiv.Perm (Point k l) :=
  (Equiv.sigmaCongrRight fun i => (S i).arc).sumCongr (Equiv.refl (Fin l))

/-- Exchange the two ends of each path on the rim. -/
def rimPartner : Equiv.Perm (Point k l) :=
  (Equiv.refl (Σ i, Fin (k i))).sumCongr (D.fillSmoothing S).arc

variable (k l) in
/-- The marked points on the rim. -/
def rimPoints : Finset (Point k l) :=
  Finset.univ.image inr

theorem mem_rimPoints {x : Point k l} : x ∈ rimPoints k l ↔ ∃ o, inr o = x := by
  simp [rimPoints]

/-- The relation of lying on one path or loop, on the marked points. -/
theorem eqvGen_holePartner_iff {x y : Point k l} :
    Relation.EqvGen (Step [holePartner S, D.arc]) x y ↔
      D.glueSetoid (holePairing S) (inr x) (inr y) := by
  have hswap : ∀ z, D.glueSetoid (holePairing S) z (glueSwap z) := fun z =>
    .rel _ _ (.inr rfl)
  constructor <;> intro h
  · induction h with
    | rel x y h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rcases x with ⟨i, j⟩ | o
        · refine .trans _ _ _ (hswap (inr (inl ⟨i, j⟩)))
            (.trans _ (inl ⟨i, inr ((S i).arc j)⟩) _ (.rel _ _ (.inl ?_)) ?_)
          · simp [glueArc, glueSwap, holePairing]
          · exact hswap (inl ⟨i, inr ((S i).arc j)⟩)
        · exact .refl _
      · exact .rel _ _ (.inl rfl)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · let π : GluePlace k l (fun _ : Fin d => Fin 0) → Point k l :=
      Sum.elim (fun z => Sum.elim (fun a => a.elim0) (fun j => inl ⟨z.1, j⟩) z.2) id
    suffices ∀ z w, D.glueSetoid (holePairing S) z w →
        Relation.EqvGen (Step [holePartner S, D.arc]) (π z) (π w) from this _ _ h
    intro z w h
    induction h with
    | rel z w h =>
      rcases h with rfl | rfl
      · rcases z with ⟨i, a | j⟩ | z
        · exact a.elim0
        · exact .rel _ _ ⟨holePartner S, by simp, rfl⟩
        · exact .rel _ _ ⟨D.arc, by simp, rfl⟩
      · rcases z with ⟨i, a | j⟩ | ⟨i, j⟩ | o
        · exact a.elim0
        all_goals exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Two points of the rim lie on one path exactly when it ends at both. -/
theorem eqvGen_inr_iff {o o' : Fin l} :
    Relation.EqvGen (Step [holePartner S, D.arc]) (inr o) (inr o') ↔
      o' = o ∨ o' = D.rimEnd S o := by
  rw [eqvGen_holePartner_iff, ← D.mem_glueClass_iff (holePairing_apply_apply S)]
  constructor
  · intro h
    refine (em (o' = o)).imp_right fun hne => ?_
    have := (D.pathPartner_eq_iff (holePairing_apply_apply S) (holePairing_ne S)
      (a := inr o) (b := inr o')).2 ⟨fun e => hne (inr_injective e).symm, h⟩
    rw [← D.inr_rimEnd S o] at this
    exact (inr_injective this).symm
  · rintro (rfl | rfl)
    · exact (D.mem_glueClass_iff (holePairing_apply_apply S)).2 (.refl _)
    · have := D.pathJoins_pathPartner (holePairing_apply_apply S) (holePairing_ne S) (inr o)
      rw [← D.inr_rimEnd S o] at this
      exact this.2

theorem holePartner_apply_apply (x : Point k l) : holePartner S (holePartner S x) = x := by
  rcases x with ⟨i, j⟩ | o <;> simp [holePartner, Smoothing.arc_arc]

theorem pairsRim : PairsRim (rimPoints k l) D.arc (holePartner S) (D.rimPartner S) where
  apply_apply := holePartner_apply_apply S
  rim_apply_apply x := by rcases x with x | o <;> simp [rimPartner, Smoothing.arc_arc]
  fixed x hx := by obtain ⟨o, rfl⟩ := mem_rimPoints.1 hx; rfl
  rim_fixed x hx := by
    rcases x with x | o
    · rfl
    · exact absurd (mem_rimPoints.2 ⟨o, rfl⟩) hx
  rim_mem x hx := by
    obtain ⟨o, rfl⟩ := mem_rimPoints.1 hx
    exact mem_rimPoints.2 ⟨_, rfl⟩
  joins x hx y hy := by
    obtain ⟨o, rfl⟩ := mem_rimPoints.1 hx
    obtain ⟨o', rfl⟩ := mem_rimPoints.1 hy
    rw [D.eqvGen_inr_iff]
    simp [rimPartner, fillSmoothing_arc]

/-- The marked points on a loop. -/
def loopPoints (C : D.HoleLoop S) : Finset (Point k l) :=
  {x | inr x ∈ C.1}

variable {D S}

theorem exists_eq_glueClass (C : D.HoleLoop S) :
    ∃ x, inr x ∈ C.1 ∧ C.1 = D.glueClass (holePairing S) (inr x) := by
  obtain ⟨hC, -⟩ := Finset.mem_filter.1 C.2
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hC
  obtain ⟨x, hx⟩ : ∃ x, D.glueSetoid (holePairing S) z (inr x) := by
    rcases z with ⟨i, a | j⟩ | x
    · exact a.elim0
    · exact ⟨inl ⟨i, j⟩, .rel _ _ (.inr rfl)⟩
    · exact ⟨x, .refl _⟩
  refine ⟨x, hz ▸ (D.mem_glueClass_iff (holePairing_apply_apply S)).2 hx, ?_⟩
  rw [← hz]
  ext w
  rw [D.mem_glueClass_iff (holePairing_apply_apply S),
    D.mem_glueClass_iff (holePairing_apply_apply S)]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ hx) h, fun h => .trans _ _ _ hx h⟩

/-- The points of a loop are one class. -/
theorem loopPoints_eq_orbitSet {C : D.HoleLoop S} {x : Point k l} (hx : x ∈ D.loopPoints S C) :
    D.loopPoints S C = orbitSet [holePartner S, D.arc] x := by
  obtain ⟨y, -, hC⟩ := exists_eq_glueClass C
  simp only [loopPoints, Finset.mem_filter, Finset.mem_univ, true_and, hC,
    D.mem_glueClass_iff (holePairing_apply_apply S)] at hx
  ext z
  simp only [loopPoints, Finset.mem_filter, Finset.mem_univ, true_and, hC,
    D.mem_glueClass_iff (holePairing_apply_apply S), mem_orbitSet, eqvGen_holePartner_iff]
  exact ⟨fun h => .trans _ _ _ (.symm _ _ hx) h, fun h => .trans _ _ _ hx h⟩

theorem loopPoints_nonempty (C : D.HoleLoop S) : (D.loopPoints S C).Nonempty :=
  (exists_eq_glueClass C).elim fun x hx => ⟨x, by simp [loopPoints, hx.1]⟩

theorem inr_notMem_loopPoints (C : D.HoleLoop S) (o : Fin l) : inr o ∉ D.loopPoints S C := by
  have h := (Finset.mem_filter.1 C.2).2 (inr o)
  simpa [loopPoints, remainingIncl] using h

theorem loopPoints_injective : Function.Injective (D.loopPoints S) := by
  intro C C' h
  obtain ⟨x, hx, hC⟩ := exists_eq_glueClass C
  obtain ⟨x', -, hC'⟩ := exists_eq_glueClass C'
  have hmem : x ∈ D.loopPoints S C' := h ▸ by simp [loopPoints, hx]
  simp only [loopPoints, Finset.mem_filter, Finset.mem_univ, true_and, hC',
    D.mem_glueClass_iff (holePairing_apply_apply S)] at hmem
  refine Subtype.ext ?_
  rw [hC, hC']
  ext w
  rw [D.mem_glueClass_iff (holePairing_apply_apply S),
    D.mem_glueClass_iff (holePairing_apply_apply S)]
  exact ⟨fun h => .trans _ _ _ hmem h, fun h => .trans _ _ _ (.symm _ _ hmem) h⟩

/-- A class without points of the rim is a loop. -/
theorem exists_loopPoints_eq {x : Point k l}
    (hx : ∀ o, inr o ∉ orbitSet [holePartner S, D.arc] x) :
    ∃ C, D.loopPoints S C = orbitSet [holePartner S, D.arc] x := by
  refine ⟨⟨D.glueClass (holePairing S) (inr x), Finset.mem_filter.2
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩, ?_⟩
  · rintro (⟨i, a⟩ | o) h
    · exact a.elim0
    · exact hx o (mem_orbitSet.2 ((D.eqvGen_holePartner_iff S).2
        ((D.mem_glueClass_iff (holePairing_apply_apply S)).1 h)))
  · exact loopPoints_eq_orbitSet (by
      simp [loopPoints, D.mem_glueClass_iff (holePairing_apply_apply S)])

variable (D S)

private theorem eq_xor_parity {n : ℕ} (f : Fin n → Bool)
    (h : ∀ j, f ((finRotate n).symm j) = !f j) (j : Fin n) :
    f j = xor (f ⟨0, j.pos⟩) (decide ((j : ℕ) % 2 = 1)) := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => simp
  | succ m ih =>
    have : NeZero n := ⟨by omega⟩
    have e : (finRotate n).symm ⟨m + 1, hm⟩ = ⟨m, by omega⟩ := by
      refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact (Nat.mod_eq_of_lt hm).symm
    have h' := h ⟨m + 1, hm⟩
    rw [e, ih (by omega)] at h'
    rcases Nat.mod_two_eq_zero_or_one m with hp | hp <;>
      simp [hp, show (m + 1) % 2 = (m % 2 + 1) % 2 by omega] at h' ⊢ <;>
      cases hh : f ⟨m + 1, hm⟩ <;> simp_all

private theorem even_of_smoothing {n : ℕ} (U : Smoothing n) : Even n := by
  have := Gluing.sum_eq_zero_of_invariant (p := U.arc) U.arc_arc U.arc_ne
    (f := fun _ => (1 : ZMod 2)) fun _ => rfl
  simpa [ZMod.natCast_eq_zero_iff_even] using this

/-- The marked points have a colouring that arcs, fillings and paths on the rim reverse. -/
theorem exists_colour (T : ∀ i, Smoothing (k i)) :
    ∃ col : Point k l → Bool, (∀ x, col (D.arc x) = !col x) ∧
      ∀ U ∈ [S, T], (∀ x ∉ rimPoints k l, col (holePartner U x) = !col x) ∧
        ∀ x ∈ rimPoints k l, col (D.rimPartner U x) = !col x := by
  have hk : ∀ i, ∑ _j : Fin (k i), (1 : ZMod 2) = 0 := fun i => by
    simp [ZMod.natCast_eq_zero_iff_even, even_of_smoothing (S i)]
  have hl : ∑ _o : Fin l, (1 : ZMod 2) = 0 := by
    have := Gluing.sum_eq_zero_of_invariant (p := D.arc) D.arc_arc D.arc_ne
      (f := fun _ => (1 : ZMod 2)) fun _ => rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_zero fun i _ => hk i, zero_add]
      at this
    exact this
  obtain ⟨F, hturn, harc⟩ := D.exists_faceFunction (g := fun _ => 1) (fun _ => rfl) hk hl
  have key : ∀ z : ZMod 2, decide (z + 1 = 1) = !decide (z = 1) := by decide
  refine ⟨fun x => decide (F x = 1), fun x => by simp only [harc, key], fun U _ => ⟨?_, ?_⟩⟩
  · rintro (⟨i, j⟩ | o) hx
    · have hrot : ∀ j : Fin (k i), decide (F (inl ⟨i, (finRotate (k i)).symm j⟩) = 1) =
          !decide (F (inl ⟨i, j⟩) = 1) := by
        intro j
        have h := hturn (inl ⟨i, (finRotate (k i)).symm j⟩)
        simp only [turn, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply,
          Equiv.apply_symm_apply] at h
        rw [h, key, Bool.not_not]
      have h₁ := eq_xor_parity (fun j => decide (F (inl ⟨i, j⟩) = 1)) hrot
      have h₂ := (U i).parity_arc j
      simp only [holePartner, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply]
      rw [h₁ j, h₁ ((U i).arc j)]
      rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one ((U i).arc j : ℕ) with hp' | hp' <;>
        simp [hp, hp'] at h₂ ⊢
    · exact absurd (mem_rimPoints.2 ⟨o, rfl⟩) hx
  · intro x hx
    obtain ⟨o, rfl⟩ := mem_rimPoints.1 hx
    have hrot : ∀ j : Fin l, decide (F (inr ((finRotate l).symm j)) = 1) =
        !decide (F (inr j) = 1) := fun j => by
      have h := hturn (inr j)
      simp only [turn, Equiv.sumCongr_apply, Sum.map_inr] at h
      rw [h, key]
    have h₁ := eq_xor_parity (fun j => decide (F (inr j) = 1)) hrot
    have h₂ := (D.fillSmoothing U).parity_arc o
    simp only [rimPartner, Equiv.sumCongr_apply, Sum.map_inr]
    rw [h₁ o, h₁ ((D.fillSmoothing U).arc o)]
    rcases Nat.mod_two_eq_zero_or_one (o : ℕ) with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one ((D.fillSmoothing U).arc o : ℕ) with hp' | hp' <;>
      simp [hp, hp'] at h₂ ⊢

end Canon.ArcCode
