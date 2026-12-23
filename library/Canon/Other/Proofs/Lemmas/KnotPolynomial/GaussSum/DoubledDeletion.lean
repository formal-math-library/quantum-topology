import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.MixedCableSum

/-!
# Deleting doubled components at a primitive sixteenth root

Where `a ^ 8 = -1` the sum over the jumps of the doubled components of a cable is a character
sum. So the bracket of the cable, unless it vanishes, is a positive multiple of that of the
diagram with the doubled components deleted.

## Main results

* `Canon.LinkDiagram.exists_bracketEval_cable_mixedCopies_eq`
-/

noncomputable section

open Finset Module

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {S : Finset D.Component} {σ : D.SublinkShading S} {a : ℂˣ}

/-- A product over the crossings of a cable of a function of their first corners, grid by grid. -/
theorem prod_cornerPoint {j : D.Component → ℕ} {M : Type*} [CommMonoid M]
    (f : Fin D.numCrossings × ℕ × ℕ → M) :
    ∏ x, f (D.cornerPoint j (x, 0)) = ∏ c, ∏ X ∈ range (D.strandCopies j (c, false)),
      ∏ Y ∈ range (D.strandCopies j (c, true)), f (c, X, Y) :=
  sum_cornerPoint (M := Additive M) f

open Classical in
/-- The crossings of two single strands. -/
def singleCrossings (S : Finset D.Component) : Finset (Fin D.numCrossings) :=
  univ.filter fun c => D.componentAt (c, false) ∈ S ∧ D.componentAt (c, true) ∈ S

/-- The crossings of the sublink stand at the crossings of two single strands. -/
theorem prod_singleCrossings {M : Type*} [CommMonoid M] (g : Fin D.numCrossings → M) :
    ∏ c ∈ singleCrossings S, g c = ∏ x, g (D.cableBase (sublinkCopies S) x) := by
  classical
  rw [← prod_image (g := D.cableBase (sublinkCopies S)) fun x _ y _ h =>
    D.cableBase_injective (sublinkCopies_le_one S) h]
  refine prod_congr (ext fun c => ?_) fun _ _ => rfl
  simp only [singleCrossings, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hc
    have hp : ∀ b, 0 < D.strandCopies (sublinkCopies S) (c, b) := fun b => by
      cases b <;> simp [strandCopies, sublinkCopies, hc]
    exact ⟨D.cableNumbering _ ⟨c, ⟨0, hp false⟩, ⟨0, hp true⟩⟩, by simp [cableBase]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨componentAt_cableBase_mem x false, componentAt_cableBase_mem x true⟩

/-- The phase of a labelling at the crossings with a doubled strand. -/
def doubledPhase (σ : D.SublinkShading S) (a : ℂˣ) (t : D.Component → ZMod 2)
    (F : Fin D.numCrossings × Fin 4 → ZMod 2) : ℂ :=
  ∏ c ∈ (singleCrossings S)ᶜ, crossingPhase σ a F c fun b => t (D.componentAt (c, b))

/-- With no values on the segments the phase at a crossing with a single strand is the product
over its grid. -/
theorem crossingPhase_eq_gridWeight {c : Fin D.numCrossings}
    (hc : D.componentAt (c, false) ∈ S ∨ D.componentAt (c, true) ∈ S)
    (F : Fin D.numCrossings × Fin 4 → ZMod 2) (t : Bool → ZMod 2) :
    crossingPhase σ a F c t =
      gridWeight σ a (mixedPoint S F (fun _ => 0) fun _ => 0) c :=
  if_pos hc

theorem jumpWeight_eq (t : D.Component → ZMod 2) (F : Fin D.numCrossings × Fin 4 → ZMod 2) :
    jumpWeight σ a t F = doubledPhase σ a t F * ∏ x, isingWeight a
      (σ.shaded (D.cableBase (sublinkCopies S) x, 0))
      (∑ i, F (D.cableBase (sublinkCopies S) x, i)) := by
  classical
  rw [jumpWeight, ← prod_compl_mul_prod (singleCrossings S), doubledPhase,
    ← prod_singleCrossings fun c => isingWeight a (σ.shaded (c, 0)) (∑ i, F (c, i))]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  simp only [singleCrossings, mem_filter, mem_univ, true_and] at hc
  rw [crossingPhase_eq_gridWeight (Or.inl hc.1), gridWeight_mixedPoint, if_pos hc.1, if_pos hc.2,
    Fin.sum_univ_four]

/-- At a crossing of a double and a single strand the phase is a function of the jump across the
double, times the sign of it and the jump on its left. -/
theorem exists_crossingPhase_eq (ha : (a : ℂ) ^ 8 = -1) (c : Fin D.numCrossings) (b : Bool)
    (hb : D.componentAt (c, b) ∉ S) (hS : D.componentAt (c, !b) ∈ S) :
    ∃ C : ZMod 2 → ℂ, C 0 = 1 ∧
      (∀ x y, C (x + y) = C x * C y * ZMod.stdAddChar (x * y)) ∧
      ∀ (t : D.Component → ZMod 2) (F : Fin D.numCrossings × Fin 4 → ZMod 2), σ.HasJumps t F →
        crossingPhase σ a F c (fun b => t (D.componentAt (c, b))) =
          C (t (D.componentAt (c, b))) *
            ZMod.stdAddChar (t (D.componentAt (c, b)) * D.cornerJump F (D.leftSlot (c, b))) := by
  obtain ⟨C, h0, hadd, hC⟩ := exists_pairFactor ha (σ.shaded (c, 0)) (b && D.isPositive c)
  refine ⟨C, h0, hadd, fun t F hF => ?_⟩
  obtain ⟨s1, s2, s3⟩ := shaded_corners σ c
  have hF0 := fun i => hF.2.1 (c, i)
  have hJ := fun i => hF.2.2 (c, i)
  have hc : ∀ i, D.componentOf (c, i) = D.componentAt (D.visitOfSlot (c, i)) :=
    fun i => (D.componentAt_visitOfSlot _).symm
  have c0 : D.componentOf (c, 0) = D.componentAt (c, false) := hc 0
  have c1 : D.componentOf (c, 1) = D.componentAt (c, true) := hc 1
  have c2 : D.componentOf (c, 2) = D.componentAt (c, false) := hc 2
  have c3 : D.componentOf (c, 3) = D.componentAt (c, true) := hc 3
  cases b
  · rw [Bool.not_false] at hS
    rw [crossingPhase_eq_gridWeight (Or.inr hS), gridWeight_mixedPoint, if_neg hb, if_pos hS]
    simp only [midValue, add_zero, hC, Bool.false_and, Bool.false_eq_true,
      if_false]
    have hsum : F (c, 0) + F (c, 3) + (F (c, 1) + F (c, 2)) = t (D.componentAt (c, false)) := by
      cases hσ : σ.shaded (c, 0)
      · simp [hσ, hb, hS] at s1 s2
        simp [s1] at s2
        have := hJ 2 s2 (by rw [c2]; exact hb)
        rw [c2] at this
        simp [cornerJump, UnorientedDiagram.turn] at this
        rw [hF0 0 hσ, hF0 1 s1, ← this]
        ring
      · simp [hσ, hb, hS] at s1 s2
        simp [s1] at s2
        simp [s2, hb] at s3
        have := hJ 0 hσ (by rw [c0]; exact hb)
        rw [c0] at this
        simp [cornerJump, UnorientedDiagram.turn] at this
        rw [hF0 2 s2, hF0 3 s3, ← this]
        ring
    rw [hsum]
    congr 3
    cases hp : D.isPositive c <;>
      simp [cornerJump, leftSlot, UnorientedDiagram.turn, outSlot, hp, add_comm]
  · rw [Bool.not_true] at hS
    rw [crossingPhase_eq_gridWeight (Or.inl hS), gridWeight_mixedPoint, if_pos hS, if_neg hb]
    simp only [midValue, add_zero, hC, Bool.true_and]
    have hsum : F (c, 0) + F (c, 1) + (F (c, 3) + F (c, 2)) = t (D.componentAt (c, true)) := by
      cases hσ : σ.shaded (c, 0)
      · simp [hσ, hS] at s1
        simp [s1, hb] at s2
        simp [s2, hS] at s3
        have := hJ 1 s1 (by rw [c1]; exact hb)
        rw [c1] at this
        simp [cornerJump, UnorientedDiagram.turn] at this
        rw [hF0 0 hσ, hF0 3 s3, ← this]
        ring
      · simp [hσ, hS] at s1
        simp [s1, hb] at s2
        simp [s2, hS] at s3
        have := hJ 3 s3 (by rw [c3]; exact hb)
        rw [c3] at this
        simp [cornerJump, UnorientedDiagram.turn] at this
        rw [hF0 1 s1, hF0 2 s2, ← this]
        ring
    rw [hsum]
    congr 3
    cases hp : D.isPositive c <;>
      simp [cornerJump, leftSlot, UnorientedDiagram.turn, outSlot, hp, add_comm]

/-- The defect of additivity of the phases at a crossing. -/
theorem crossingPhase_add (ha : (a : ℂ) ^ 8 = -1) {t t' : D.Component → ZMod 2}
    (ht : t ∈ jumpSpace S) (ht' : t' ∈ jumpSpace S)
    {F F' : Fin D.numCrossings × Fin 4 → ZMod 2} (hF : σ.HasJumps t F) (hF' : σ.HasJumps t' F')
    {c : Fin D.numCrossings} (hc : c ∉ singleCrossings S) :
    crossingPhase σ a (F + F') c (fun b => (t + t') (D.componentAt (c, b))) =
      crossingPhase σ a F c (fun b => t (D.componentAt (c, b))) *
        crossingPhase σ a F' c (fun b => t' (D.componentAt (c, b))) *
        ZMod.stdAddChar (∑ b, (t (D.componentAt (c, b)) * t' (D.componentAt (c, b)) *
            (if D.componentAt (c, !b) ∈ S then 1 else 0) +
          t (D.componentAt (c, b)) * D.cornerJump F' (D.leftSlot (c, b)) +
          t' (D.componentAt (c, b)) * D.cornerJump F (D.leftSlot (c, b)) +
          t (D.componentAt (c, b)) * t' (D.componentAt (c, !b)))) := by
  simp only [singleCrossings, mem_filter, mem_univ, true_and] at hc
  have hsingle : ∀ b, D.componentAt (c, b) ∉ S → D.componentAt (c, !b) ∈ S →
      crossingPhase σ a (F + F') c (fun b => (t + t') (D.componentAt (c, b))) =
        crossingPhase σ a F c (fun b => t (D.componentAt (c, b))) *
          crossingPhase σ a F' c (fun b => t' (D.componentAt (c, b))) *
          ZMod.stdAddChar (t (D.componentAt (c, b)) * t' (D.componentAt (c, b)) +
            t (D.componentAt (c, b)) * D.cornerJump F' (D.leftSlot (c, b)) +
            t' (D.componentAt (c, b)) * D.cornerJump F (D.leftSlot (c, b))) := by
    intro b hb hS
    obtain ⟨C, -, hadd, hC⟩ := exists_crossingPhase_eq (σ := σ) ha c b hb hS
    rw [hC _ _ (hF.add hF'), hC _ _ hF, hC _ _ hF', Pi.add_apply, hadd,
      show D.cornerJump (F + F') (D.leftSlot (c, b)) = D.cornerJump F (D.leftSlot (c, b)) +
        D.cornerJump F' (D.leftSlot (c, b)) by simp only [cornerJump, Pi.add_apply]; ring]
    simp only [mul_add, add_mul, AddChar.map_add_eq_mul]
    ring
  by_cases hl : D.componentAt (c, false) ∈ S
  · have hu : D.componentAt (c, true) ∉ S := fun h => hc ⟨hl, h⟩
    rw [hsingle true hu hl, Fintype.sum_bool]
    simp [hl, hu, ht.1 _ hl, ht'.1 _ hl]
  by_cases hu : D.componentAt (c, true) ∈ S
  · rw [hsingle false hl hu, Fintype.sum_bool]
    simp [hl, hu, ht.1 _ hu, ht'.1 _ hu]
  have hJ : ∀ {u : D.Component → ZMod 2} {G : Fin D.numCrossings × Fin 4 → ZMod 2},
      σ.HasJumps u G → ∀ b, D.cornerJump G (D.leftSlot (c, b)) =
        if σ.shaded (c, 0) then u (D.componentAt (c, !b)) else 0 := by
    intro u G hG b
    obtain ⟨s1, s2, s3⟩ := shaded_corners σ c
    simp [hl, hu] at s1 s2 s3
    have hx : ∀ i, σ.shaded (c, i) = σ.shaded (c, 0) := fun i => by
      fin_cases i <;> simp [s1, s2, s3]
    have hco : D.componentOf (D.leftSlot (c, b)) = D.componentAt (c, !b) :=
      D.componentOf_leftSlot (c, b)
    have hcS : D.componentOf (D.leftSlot (c, b)) ∉ S := by rw [hco]; cases b <;> assumption
    split_ifs with hσ
    · rw [← hco]
      exact hG.2.2 _ ((hx _).trans hσ) hcS
    · have hoff : σ.shaded (D.leftSlot (c, b)) = false :=
        (hx _).trans (Bool.not_eq_true _ ▸ hσ)
      rw [cornerJump, hG.2.1 _ hoff, hG.2.1 _ (by
        rw [σ.shaded_turn, hoff, decide_eq_false hcS]; rfl), add_zero]
  rw [crossingPhase, crossingPhase, crossingPhase, if_neg (by simp [hl, hu]),
    if_neg (by simp [hl, hu]), if_neg (by simp [hl, hu]), Fintype.sum_bool]
  simp only [hJ hF, hJ hF', Bool.not_true, Bool.not_false, if_neg hl, if_neg hu, mul_zero,
    zero_add, Pi.add_apply, ← AddChar.map_add_eq_mul]
  congr 1
  split_ifs <;> grind

/-- The phase is a character of the jumps. -/
theorem doubledPhase_add (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar) {t t' : D.Component → ZMod 2}
    (ht : t ∈ jumpSpace S) (ht' : t' ∈ jumpSpace S)
    {F F' : Fin D.numCrossings × Fin 4 → ZMod 2} (hF : σ.HasJumps t F) (hF' : σ.HasJumps t' F') :
    doubledPhase σ a (t + t') (F + F') = doubledPhase σ a t F * doubledPhase σ a t' F' := by
  classical
  simp only [doubledPhase]
  rw [prod_congr rfl fun c hc => crossingPhase_add ha ht ht' hF hF' (mem_compl.1 hc),
    prod_mul_distrib, prod_mul_distrib, ← stdAddChar_two_sum]
  have hz : ∀ c ∈ singleCrossings S, ∀ b, t (D.componentAt (c, b)) = 0 ∧
      t' (D.componentAt (c, b)) = 0 := fun c hc b => by
    simp only [singleCrossings, mem_filter, mem_univ, true_and] at hc
    cases b <;> [exact ⟨ht.1 _ hc.1, ht'.1 _ hc.1⟩; exact ⟨ht.1 _ hc.2, ht'.1 _ hc.2⟩]
  rw [sum_subset (subset_univ _) fun c _ hc => sum_eq_zero fun b _ => by
    simp only [mem_compl, not_not] at hc
    simp [hz c hc b], ← Fintype.sum_prod_type']
  simp only [sum_add_distrib]
  rw [D.sum_componentAt_mul_eq_zero hD (fun i => t i * t' i) fun i => if i ∈ S then 1 else 0,
    sum_mul_cornerJump_leftSlot hF'.1 t, sum_mul_cornerJump_leftSlot hF.1 t',
    D.sum_componentAt_mul_eq_zero hD t t']
  simp

/-- The phase does not change along functions without jumps. -/
theorem doubledPhase_add_face (ha : (a : ℂ) ^ 8 = -1) {t : D.Component → ZMod 2}
    (ht : t ∈ jumpSpace S) {F f : Fin D.numCrossings × Fin 4 → ZMod 2} (hF : σ.HasJumps t F)
    (hf : σ.HasJumps 0 f) : doubledPhase σ a t (F + f) = doubledPhase σ a t F := by
  classical
  have h1 : ∀ c ∈ (singleCrossings S)ᶜ,
      crossingPhase σ a (F + f) c (fun b => t (D.componentAt (c, b))) =
        crossingPhase σ a F c (fun b => t (D.componentAt (c, b))) *
          ZMod.stdAddChar (∑ b, t (D.componentAt (c, b)) * D.cornerJump f (D.leftSlot (c, b))) := by
    intro c hc
    simp only [singleCrossings, mem_compl, mem_filter, mem_univ, true_and] at hc
    have hsingle : ∀ b, D.componentAt (c, b) ∉ S → D.componentAt (c, !b) ∈ S →
        crossingPhase σ a (F + f) c (fun b => t (D.componentAt (c, b))) =
          crossingPhase σ a F c (fun b => t (D.componentAt (c, b))) *
            ZMod.stdAddChar (t (D.componentAt (c, b)) * D.cornerJump f (D.leftSlot (c, b))) := by
      intro b hb hS
      obtain ⟨C, -, -, hC⟩ := exists_crossingPhase_eq (σ := σ) ha c b hb hS
      have := hF.add hf
      rw [add_zero] at this
      rw [hC _ _ this, hC _ _ hF,
        show D.cornerJump (F + f) (D.leftSlot (c, b)) = D.cornerJump F (D.leftSlot (c, b)) +
          D.cornerJump f (D.leftSlot (c, b)) by simp only [cornerJump, Pi.add_apply]; ring,
        mul_add, AddChar.map_add_eq_mul, mul_assoc]
    by_cases hl : D.componentAt (c, false) ∈ S
    · rw [hsingle true (fun h => hc ⟨hl, h⟩) hl, Fintype.sum_bool]
      simp [ht.1 _ hl]
    by_cases hu : D.componentAt (c, true) ∈ S
    · rw [hsingle false hl hu, Fintype.sum_bool]
      simp [ht.1 _ hu]
    have hL : ∀ b, D.cornerJump f (D.leftSlot (c, b)) = 0 := fun b => by
      refine σ.cornerJump_eq_zero hf ?_
      rw [D.componentOf_leftSlot]
      cases b <;> assumption
    simp [crossingPhase, hl, hu, hL]
  simp only [doubledPhase]
  rw [prod_congr rfl h1, prod_mul_distrib, ← stdAddChar_two_sum]
  have hz : ∀ c ∈ singleCrossings S, ∀ b, t (D.componentAt (c, b)) = 0 := fun c hc b => by
    simp only [singleCrossings, mem_filter, mem_univ, true_and] at hc
    cases b <;> [exact ht.1 _ hc.1; exact ht.1 _ hc.2]
  rw [sum_subset (subset_univ _) fun c _ hc => sum_eq_zero fun b _ => by
    simp only [mem_compl, not_not] at hc
    simp [hz c hc b], ← Fintype.sum_prod_type', sum_mul_cornerJump_leftSlot hf.1 t,
    AddChar.map_zero_eq_one, mul_one]

/-- There is a function with given jumps that adds up to nothing round each crossing of the
sublink. -/
theorem exists_hasJumps_flat (hD : D.IsPlanar) {t : D.Component → ZMod 2}
    (ht : t ∈ jumpSpace S) :
    ∃ f, σ.HasJumps t f ∧ ∀ c ∈ singleCrossings S, ∑ i, f (c, i) = 0 := by
  obtain ⟨p, hturn, hedge⟩ := hD.exists_parityPotential t
  refine ⟨fun x => if σ.shaded x then p x else 0, ⟨fun x => ?_, fun x hx => by simp [hx],
    fun x hx hS => ?_⟩, fun c hc => ?_⟩
  · dsimp only
    rw [σ.shaded_face, hturn, hedge, D.componentOf_edge, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  · simp [cornerJump, hx, σ.shaded_turn, hS, hturn, CharTwo.add_self_eq_zero, ← add_assoc]
  · simp only [singleCrossings, mem_filter, mem_univ, true_and] at hc
    obtain ⟨s1, s2, s3⟩ := shaded_corners σ c
    simp [hc] at s1 s2 s3
    have hstep : ∀ i : Fin 4, p (c, i + 1) = p (c, i) := fun i => by
      refine (hturn (c, i)).trans ?_
      rw [← D.componentAt_visitOfSlot, ht.1 _ ?_, add_zero]
      fin_cases i <;> simpa [visitOfSlot] using (by tauto : _ ∈ S)
    have h1 : p (c, 1) = p (c, 0) := hstep 0
    have h2 : p (c, 2) = p (c, 1) := hstep 1
    have h3 : p (c, 3) = p (c, 2) := hstep 2
    rw [Fin.sum_univ_four]
    cases hσ : σ.shaded (c, 0) <;>
      simp [s1, s2, s3, hσ, h1, h2, h3, CharTwo.add_self_eq_zero]

open Classical in
/-- The functions with given jumps are the translates of one of them. -/
theorem sum_jumpWeight_eq (ha : (a : ℂ) ^ 8 = -1) {t : D.Component → ZMod 2}
    (ht : t ∈ jumpSpace S) {p : Fin D.numCrossings × Fin 4 → ZMod 2} (hp : σ.HasJumps t p)
    (hflat : ∀ c ∈ singleCrossings S, ∑ i, p (c, i) = 0) :
    ∑ F ∈ univ.filter (σ.HasJumps t), jumpWeight σ a t F =
      doubledPhase σ a t p * ∑ f : σ.faceSpace, ∏ x, isingWeight a
        (σ.shaded (D.cableBase (sublinkCopies S) x, 0)) (σ.cornerSums f x) := by
  have hadd : ∀ {F}, σ.HasJumps t F → σ.HasJumps 0 (p + F) := fun hF => by
    have h := hp.add hF
    rwa [show t + t = 0 from funext fun i => CharTwo.add_self_eq_zero _] at h
  have hback : ∀ F : Fin D.numCrossings × Fin 4 → ZMod 2, p + (p + F) = F := fun F =>
    funext fun i => by simp [← add_assoc, CharTwo.add_self_eq_zero]
  have hw : ∀ f : σ.faceSpace, doubledPhase σ a t p * ∏ x, isingWeight a
      (σ.shaded (D.cableBase (sublinkCopies S) x, 0)) (σ.cornerSums f x) =
        jumpWeight σ a t (p + f.1) := fun f => by
    rw [jumpWeight_eq, doubledPhase_add_face ha ht hp (σ.mem_faceSpace.1 f.2)]
    refine congrArg (_ * ·) (prod_congr rfl fun x _ => congrArg _ ?_)
    simp only [SublinkShading.cornerSums, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      sum_add_distrib]
    rw [hflat _ (by simp [singleCrossings, componentAt_cableBase_mem]), zero_add]
  rw [mul_sum, sum_congr rfl fun f _ => hw f]
  refine (sum_bij' (fun f _ => p + f.1) (fun F hF => ⟨p + F, hadd (mem_filter.1 hF).2⟩)
    (fun f _ => mem_filter.2 ⟨mem_univ _, by simpa using hp.add (σ.mem_faceSpace.1 f.2)⟩)
    (fun _ _ => mem_univ _) (fun f _ => Subtype.ext (hback _)) (fun F _ => hback F)
    fun _ _ => rfl).symm

open Classical in
/-- The sum over the jumps is the number of jumps, or zero, times the sum over the functions
without jumps. -/
theorem exists_sum_jumpWeight_eq (ha : (a : ℂ) ^ 8 = -1) (hD : D.IsPlanar)
    (σ : D.SublinkShading S) :
    ∃ n : ℕ, ∑ t ∈ univ.filter (· ∈ jumpSpace S), ∑ F ∈ univ.filter (σ.HasJumps t),
        jumpWeight σ a t F =
      n * ∑ f : σ.faceSpace, ∏ x, isingWeight a
        (σ.shaded (D.cableBase (sublinkCopies S) x, 0)) (σ.cornerSums f x) := by
  have hex : ∀ t : jumpSpace S, ∃ f, σ.HasJumps t.1 f ∧
      ∀ c ∈ singleCrossings S, ∑ i, f (c, i) = 0 := fun t => exists_hasJumps_flat hD t.2
  choose p hp hflat using hex
  let χ : jumpSpace S → ℂ := fun t => doubledPhase σ a t.1 (p t)
  have hindep : ∀ (t : jumpSpace S) F, σ.HasJumps t.1 F → doubledPhase σ a t.1 F = χ t := by
    intro t F hF
    have hd : σ.HasJumps 0 (p t + F) := by
      simpa [show t.1 + t.1 = 0 from funext fun i => CharTwo.add_self_eq_zero _] using
        (hp t).add hF
    rw [show F = p t + (p t + F) from funext fun i => by
      simp [← add_assoc, CharTwo.add_self_eq_zero]]
    exact doubledPhase_add_face ha t.2 (hp t) hd
  have hmul : ∀ t t', χ (t + t') = χ t * χ t' := fun t t' => by
    rw [← hindep _ _ ((hp t).add (hp t'))]
    exact doubledPhase_add ha hD t.2 t'.2 (hp t) (hp t')
  have hinner : ∀ t : jumpSpace S, ∑ F ∈ univ.filter (σ.HasJumps t.1), jumpWeight σ a t.1 F =
      χ t * ∑ f : σ.faceSpace, ∏ x, isingWeight a
        (σ.shaded (D.cableBase (sublinkCopies S) x, 0)) (σ.cornerSums f x) := fun t =>
    sum_jumpWeight_eq ha t.2 (hp t) (hflat t)
  refine ⟨if ∀ t, χ t = 1 then Fintype.card (jumpSpace S) else 0, ?_⟩
  refine (sum_subtype (p := (· ∈ jumpSpace S)) (F := inferInstanceAs (Fintype (jumpSpace S))) _
    (fun t => mem_filter.trans (and_iff_right (mem_univ t))) _).trans ?_
  refine (sum_congr rfl fun t _ => hinner t).trans ((sum_mul _ _ _).symm.trans ?_)
  refine congrArg (· * _) ?_
  by_cases h : ∀ t, χ t = 1
  · rw [if_pos h, sum_congr rfl fun t _ => h t, sum_const, card_univ, nsmul_one]
  · rw [if_neg h, Nat.cast_zero]
    obtain ⟨t₀, ht₀⟩ := not_forall.1 h
    have hshift : χ t₀ * ∑ t, χ t = ∑ t, χ t := by
      rw [mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft t₀) _ _ fun t => (hmul t₀ t).symm
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 ht₀)
    rw [sub_mul, one_mul, hshift, sub_self]

/-- Where `a ^ 8 = -1` and a circle is the positive root of two, the bracket of a cable with one
parallel of some components and two of the others is zero or a positive multiple of that of the
diagram with the others deleted. -/
theorem exists_bracketEval_cable_mixedCopies_eq (ha : (a : ℂ) ^ 8 = -1)
    (hδ : bracketEval a circleValue = (Real.sqrt 2 : ℝ)) (hD : D.IsPlanar)
    (hsub : (D.cable (sublinkCopies S)).IsPlanar)
    (hne : bracketEval a (D.cable (D.mixedCopies S)).kauffmanBracket ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ bracketEval a (D.cable (D.mixedCopies S)).kauffmanBracket =
      r * bracketEval a (D.cable (sublinkCopies S)).kauffmanBracket := by
  classical
  have hj : ∀ i, 0 < D.mixedCopies S i := mixedCopies_pos
  have hP := isPlanar_cable hD hj
  obtain ⟨s⟩ := hP.nonempty_shading
  let σ := faceShading hj s hD
  obtain ⟨s', hs'⟩ := σ.exists_shading
  have hsq := bracketEval_circleValue_sq_of_pow_eight ha
  have e1 := s.pow_mul_bracketEval_eq_sum hsq hP
  have e2 := s'.pow_mul_bracketEval_eq_sum hsq hsub
  obtain ⟨r₁, hr₁, hfaces⟩ := σ.exists_sum_eq_sum_potentials hs' hD
  obtain ⟨r₂, hr₂, hjumps⟩ := exists_sum_weights_eq_sum_jumps ha σ
  obtain ⟨n, hn⟩ := exists_sum_jumpWeight_eq ha hD σ
  have hsum : ∑ u : s.potentials (ZMod 2), ∏ x, isingWeight a (s.shaded (x, 0))
      (u.1 (x, 0) - u.1 (x, 2)) = (r₂ : ℂ) * (n * (r₁ * ∑ u : s'.potentials (ZMod 2),
        ∏ x, isingWeight a (s'.shaded (x, 0)) (u.1 (x, 0) - u.1 (x, 2)))) := by
    have hcell : ∀ u : s.potentials (ZMod 2), ∏ x, isingWeight a (s.shaded (x, 0))
        (u.1 (x, 0) - u.1 (x, 2)) = ∏ c, gridWeight σ a (pointValue hj s u.1) c := fun u => by
      rw [prod_congr rfl fun x _ => show isingWeight a (s.shaded (x, 0))
          (u.1 (x, 0) - u.1 (x, 2)) = (fun P => isingWeight a (pointShaded hj s P)
            (cellDiff (pointValue hj s u.1) P)) (D.cornerPoint _ (x, 0)) from by
        rw [shaded_eq_pointShaded (hj := hj) hD (x, 0), sub_eq_cellDiff (hj := hj) hD u.2],
        prod_cornerPoint fun P => isingWeight a (pointShaded hj s P)
          (cellDiff (pointValue hj s u.1) P)]
      exact prod_congr rfl fun c _ => prod_congr rfl fun X hX => prod_congr rfl fun Y hY => by
        rw [pointShaded_eq_faceShading hj s hD c (mem_range.1 hX).le (mem_range.1 hY).le]
    rw [sum_congr rfl fun u _ => hcell u, sum_potentials_eq_sum_mixedPoint hj s hD
      (fun G => ∏ c, gridWeight σ a G c) fun G G' hG => ?_, hjumps, hn,
      hfaces fun k => ∏ x, isingWeight a (σ.shaded (D.cableBase (sublinkCopies S) x, 0)) (k x)]
    · simp only [hs']
    · refine prod_congr rfl fun c _ => prod_congr rfl fun X hX => prod_congr rfl fun Y hY => ?_
      have hx := mem_range.1 hX
      have hy := mem_range.1 hY
      simp only [cellDiff]
      rw [hG c X Y hx.le hy.le, hG c (X + 1) Y hx hy.le, hG c X (Y + 1) hx.le hy,
        hG c (X + 1) (Y + 1) hx hy]
  have hw : ∀ sh t, (a : ℂ) * UnorientedDiagram.Shading.joinWeight (bracketEval a circleValue) 0 sh
      t + (a : ℂ)⁻¹ * UnorientedDiagram.Shading.joinWeight (bracketEval a circleValue) 1 sh t =
        isingWeight a sh t := fun _ _ => rfl
  simp only [hw] at e1 e2
  rw [hsum] at e1
  rw [hδ] at e1 e2
  set q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hq
  have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [hne, hq0] at e1
  set p₁ := finrank (ZMod 2) (s.potentials (ZMod 2))
  set p₂ := finrank (ZMod 2) (s'.potentials (ZMod 2))
  set f₁ := (D.cable (D.mixedCopies S)).numFreeCircles
  set f₂ := (D.cable (sublinkCopies S)).numFreeCircles
  refine ⟨Real.sqrt 2 ^ f₁ * r₂ * n * r₁ * Real.sqrt 2 ^ p₂ / (Real.sqrt 2 ^ p₁ * Real.sqrt 2 ^ f₂),
    by positivity, ?_⟩
  push_cast
  rw [← hq]
  field_simp
  linear_combination (q ^ f₂) * e1 - (r₂ * n * r₁ * q ^ f₁) * e2

end Canon.LinkDiagram

end
