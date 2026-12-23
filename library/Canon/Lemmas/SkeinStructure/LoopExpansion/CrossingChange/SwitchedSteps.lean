/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.DecoratedSteps
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SelfTwist
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Writhe
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# Changed crossings on the edges

On the edges the levels of a diagram are the levels with other kinds of crossings, with a power of
the twist of the band through its two places inserted above every changed crossing, times twists
of single edges.  For a knot diagram whose crossings join opposite directions the single edges give
a framing series, and the value at framing zero is that of the levels with the bands inserted,
corrected by the self-writhe of the changed diagram.

## Main definitions

* `SkeinStructure.LoopExpansion.pairBand N a`: the band through the places `a` and `a + 1`.
* `SkeinStructure.LoopExpansion.switchBands R N D b`: the levels with the bands.

## Main results

* `SkeinStructure.LoopExpansion.exists_selfTwists_steps_eq`: the chords of the levels.
* `SkeinStructure.LoopExpansion.exists_zeroFramedValue_eq_switched`: the value at framing zero.
* `SkeinStructure.LoopExpansion.exists_beads_zeroFramedValue_switched`: the same with one bead.
-/

open StrandChord StrandChord.SlicedPlat GradedCompletion
open StrandChord.CompletedChordAlgebra
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ}

/-- The band through the places `a` and `a + 1`. -/
def pairBand (N a : ℕ) (c : Fin N) : Option (Fin 1) :=
  (BraidRep.pair N a c).map fun _ => 0

/-- The one strand at the place `a`. -/
def placeOn (N a : ℕ) (c : Fin N) : Option (Fin 1) :=
  if c.val = a then some 0 else none

/-- The square of the element of a crossing is the twist of the band less the twists of its two
places. -/
theorem rPair_mul_rPair (a : ℕ) :
    rPair (R := R) N a * rPair N a = pullU R (pairBand N a) (rMatrix R 0 0) *
      ((pullU R (placeOn N a) (rMatrix R 0 0))⁻¹ *
        (pullU R (placeOn N (a + 1)) (rMatrix R 0 0))⁻¹) := by
  have h0 : pullU R (fun c : Fin 2 => if c = 0 then some (0 : Fin 1) else none) (rMatrix R 0 0) =
      rMatrix R 0 0 := pullU_rMatrix_self_of_filter R _ (by decide)
  have h1 : pullU R (fun c : Fin 2 => if c = 1 then some (0 : Fin 1) else none) (rMatrix R 0 0) =
      rMatrix R 1 1 := pullU_rMatrix_self_of_filter R _ (by decide)
  have hb := pullU_band_rMatrix (R := R) (a := (0 : Fin 2)) (b := 1) (by decide)
    (f := fun _ => some (0 : Fin 1)) (by decide)
  have e : ∀ (g : Fin 2 → Option (Fin 1)) (g' : Fin N → Option (Fin 1)),
      (∀ c, (BraidRep.pair N a c).bind g = g' c) →
      pullU R (BraidRep.pair N a) (pullU R g (rMatrix R 0 0)) = pullU R g' (rMatrix R 0 0) :=
    fun g g' hg => by rw [pullU_pullU, funext hg]
  have hc : ∀ (i : Fin 2) (y : (CompletedChordAlgebra R (Fin 2))ˣ), Commute (rMatrix R i i) y :=
    fun i y => Units.ext (commute_rMatrix_self R i y.val).eq
  rw [rPair, ← map_mul, show rMatrix R (0 : Fin 2) 1 * rMatrix R 0 1 =
      pullU R (fun _ => some (0 : Fin 1)) (rMatrix R 0 0) *
        ((rMatrix R 0 0)⁻¹ * (rMatrix R 1 1)⁻¹) by
      rw [hb, ((hc 0 _).inv_left.mul_left (hc 1 _).inv_left).eq.symm, (hc 0 (rMatrix R 1 1)).eq]
      simp [mul_assoc],
    map_mul, map_mul, map_inv, map_inv, ← h0, ← h1, e _ (pairBand N a), e _ (placeOn N a),
    e _ (placeOn N (a + 1))]
  all_goals intro c; simp only [pairBand, placeOn, BraidRep.pair]; split_ifs <;> simp_all

/-- The twist of one place is central. -/
theorem placeOn_twist_mem_center (a : ℕ) :
    pullU R (placeOn N a) (rMatrix R 0 0) ∈ Subgroup.center _ := by
  refine Subgroup.mem_center_iff.2 fun y => Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_pullU]
  rcases Nat.lt_or_ge a N with ha | ha
  · rw [show placeOn N a = beadOn ⟨a, ha⟩ from
      funext fun c => by simp [placeOn, beadOn, Fin.ext_iff]]
    exact (commute_pull_beadOn _ _ y.val).eq
  · rw [← val_pullU, CompletedChordAlgebra.pullU_rMatrix_eq_one R _
      (Or.inl fun c => by simp [placeOn, show c.val ≠ a by omega]), Units.val_one, one_mul,
      mul_one]

variable {k : ℕ} (D : ParenthesizedDiagram k) (b : ℕ → Bool)

variable (R N) in
/-- The levels with other kinds of crossings, with the power of the twist of the band of every
changed crossing to insert above it. -/
def switchBands : List (Level.Shape × (ℕ → (CompletedChordAlgebra R (Fin N))ˣ)) :=
  (List.finRange D.levels.length).map fun j : Fin D.levels.length =>
    (shapeWithPos (b j) D.levels[(j : ℕ)], fun d => pullU R (pairBand N (2 * d + crossingPlace D j))
        (rMatrix R 0 0) ^
      switchExponent D (b j) j)

/-- The levels under the bands are those of the diagram with other kinds of crossings. -/
theorem map_fst_switchBands : (switchBands R N D b).map Prod.fst = (withPos D b).levels := by
  apply List.ext_getElem
  · simp [switchBands, levels_withPos D b]
  · intro j h₁ h₂
    simp only [switchBands, levels_withPos D b, List.getElem_map, List.getElem_finRange,
      List.getElem_mapIdx, Fin.cast_mk]

/-- The bands are one series on one strand for every changed crossing, cabled with its pair of
places. -/
theorem switchBands_eq :
    switchBands R N D b = (List.finRange D.levels.length).map fun j : Fin D.levels.length =>
      (shapeWithPos (b j) D.levels[(j : ℕ)], fun d =>
        if switchExponent D (b j) j ≠ 0 then
          pullU R (BraidRep.pair N (2 * d + crossingPlace D j))
            (pullU R (fun _ => some (0 : Fin 1)) (rMatrix R 0 0 ^ switchExponent D (b j) j))
        else 1) := by
  refine List.map_congr_left fun j _ => congrArg (Prod.mk _) (funext fun d => ?_)
  split_ifs with he
  · rw [map_zpow, map_zpow, pullU_pullU]
    refine congrArg (fun f => pullU R f (rMatrix R 0 0) ^ switchExponent D (b j) j)
      (funext fun c => ?_)
    simp only [pairBand]
    cases BraidRep.pair N (2 * d + crossingPlace D j) c <;> rfl
  · rw [not_not.1 he, zpow_zero]

/-- Levels with other kinds of crossings end the same pairs. -/
theorem deadAt_mapIdx_withPos (ls : List Level.Shape) (c : ℕ → Bool) (d j : ℕ) :
    deadAt (ls.mapIdx fun i l => shapeWithPos (c i) l) d j = deadAt ls d j := by
  induction ls generalizing c d j with
  | nil => rfl
  | cons l ls ih =>
    cases j with
    | zero => rw [deadAt_zero, deadAt_zero]
    | succ j =>
      rw [List.mapIdx_cons]
      show deadAt _ ((shapeWithPos (c 0) l).deadBelow d) j = deadAt ls (l.deadBelow d) j
      rw [ih (fun i => c (i + 1))]
      cases l <;> rfl

variable {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)

/-- **The chords of the levels on the edges.** They are those of the levels with other kinds of
crossings and the bands inserted, times powers of the twists of single edges whose exponents add
up to minus twice the exponents of the switches. -/
theorem exists_selfTwists_steps_eq :
    (steps h (2 * D.maxima) D.levels D.dirs 0).right =
        (decoratedSteps h (2 * D.maxima) (switchBands R _ D b) D.dirs 0).right ∧
      ∃ l : List (Fin (2 * D.maxima) × ℤ),
        (steps h (2 * D.maxima) D.levels D.dirs 0).left =
          (decoratedSteps h (2 * D.maxima) (switchBands R _ D b) D.dirs 0).left *
            (l.map fun x => pullU R (beadOn x.1) (rMatrix R 0 0 ^ x.2)).prod ∧
        (l.map Prod.snd).sum =
          -2 * ∑ j ∈ Finset.range D.levels.length, switchExponent D (b j) j := by
  set n := D.levels.length
  set M := 2 * D.maxima
  set e : Fin n → ℤ := fun j => switchExponent D (b j) j
  set s : Fin n → Level.Shape := fun j => shapeWithPos (b j) D.levels[(j : ℕ)]
  set B : Fin n → ℕ → (CompletedChordAlgebra R (Fin M))ˣ := fun j d =>
    pullU R (pairBand M (2 * d + crossingPlace D j)) (rMatrix R 0 0) ^ e j
  set S : Fin n → ℕ → (CompletedChordAlgebra R (Fin M))ˣ := fun j d =>
    (pullU R (placeOn M (2 * d + crossingPlace D j)) (rMatrix R 0 0) *
      pullU R (placeOn M (2 * d + crossingPlace D j + 1)) (rMatrix R 0 0)) ^ (-e j)
  have hS : ∀ j d, S j d ∈ Subgroup.center _ := fun j d => Subgroup.zpow_mem _
    (Subgroup.mul_mem _ (placeOn_twist_mem_center _) (placeOn_twist_mem_center _)) _
  have hsteps : steps h M D.levels D.dirs 0 =
      decoratedSteps h M ((List.finRange n).map fun j => (s j, fun d => B j d * S j d))
        D.dirs 0 := by
    refine steps_eq_decoratedSteps h
      (List.forall₂_iff_get.2 ⟨by simp [n], fun j hj _ d => ?_⟩) _ _
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.cast_mk, s, B,
      S, e]
    have hget : D.levels[j]? = some D.levels[j] := List.getElem?_eq_getElem hj
    cases hl : D.levels[j] with
    | crossing pos t i =>
      rename_i hi
      refine ⟨by simp [shapeWithPos, deadBelow],
        fun _ _ => by simp [shapeWithPos]; rfl, ?_⟩
      set band := pullU R (pairBand M (2 * d + i)) (rMatrix R 0 0)
      set t₁ := pullU R (placeOn M (2 * d + i)) (rMatrix R 0 0)
      set t₂ := pullU R (placeOn M (2 * d + i + 1)) (rMatrix R 0 0)
      have hcomm : ∀ y, Commute (t₁ * t₂) y := fun y =>
        ((Subgroup.mem_center_iff.1 (Subgroup.mul_mem _ (placeOn_twist_mem_center _)
          (placeOn_twist_mem_center _))) y).symm
      have hsq : band * (t₁ * t₂)⁻¹ = rPair M (2 * d + i) * rPair M (2 * d + i) := by
        rw [rPair_mul_rPair, mul_inv_rev,
          (Subgroup.mem_center_iff.1 (inv_mem (placeOn_twist_mem_center (2 * d + i + 1)))) t₁⁻¹]
      have hp : ∀ z : ℤ, band ^ z * (t₁ * t₂) ^ (-z) =
          (rPair M (2 * d + i) * rPair M (2 * d + i)) ^ z := fun z => by
        rw [zpow_neg, ← inv_zpow, ← ((hcomm band).inv_left.symm).mul_zpow, hsq]
      have hplace : crossingPlace D j = i := by simp [crossingPlace, hget, hl]
      rw [hplace, hp]
      simp only [switchExponent, hget, hl, shapeWithPos, chordsEl]
      cases b j <;> cases pos <;> simp [mul_assoc]
    | cap t i => simp [switchExponent, hget, hl, shapeWithPos]
    | cup t i => simp [switchExponent, hget, hl, shapeWithPos]
    | move rev t i A B C =>
      simp [switchExponent, hget, hl, shapeWithPos]
  have hbands : switchBands R M D b = (List.finRange n).map fun j => (s j, B j) := rfl
  refine ⟨?_, ?_⟩
  · rw [hsteps, right_decoratedSteps, right_decoratedSteps, hbands, List.map_map, List.map_map]
    rfl
  rw [hsteps, left_decoratedSteps_mul h s B S hS, ← hbands]
  set ls := (List.finRange n).map s
  have hls : ls = (withPos D b).levels := by
    rw [← map_fst_switchBands (R := R) (N := M) D b, hbands, List.map_map]
    rfl
  -- every factor is a product of two powers of twists of single edges
  have key : ∀ (σ : Equiv.Perm (Fin M)) (j : Fin n) (d : ℕ), d = deadAt ls 0 j →
      ∃ l : List (Fin M × ℤ), permAut R (Fin M) σ (S j d) =
          (l.map fun x => pullU R (beadOn x.1) (rMatrix R 0 0 ^ x.2)).prod ∧
        (l.map Prod.snd).sum = -2 * e j := by
    intro σ j d hd
    by_cases he : e j = 0
    · exact ⟨[], by simp [S, he], by simp [he]⟩
    obtain ⟨pos, t, i, hi, hl⟩ :
        ∃ pos t i, ∃ hi, D.levels[(j : ℕ)] = .crossing pos t i (hi := hi) := by
      have hget := List.getElem?_eq_getElem j.2
      cases hl : D.levels[(j : ℕ)] with
      | crossing pos t i => exact ⟨pos, t, i, _, hl⟩
      | cap t i =>
        exact absurd (by simp [e, switchExponent, hget, hl]) he
      | cup t i =>
        exact absurd (by simp [e, switchExponent, hget, hl]) he
      | move rev t i A B C =>
        exact absurd (by simp [e, switchExponent, hget, hl]) he
    have hfit : 2 * d + i + 1 < M := by
      have h' := D.edge_lt ⟨_, (mem_cutPoints_crossing D j.2 hl).2⟩
      rw [hd, hls, levels_withPos D b, deadAt_mapIdx_withPos]
      exact h'
    have hplace : crossingPlace D (j : ℕ) = i := by
      simp [crossingPlace, List.getElem?_eq_getElem j.2, hl]
    have hon : ∀ a (ha : a < M), permAut R (Fin M) σ (pullU R (placeOn M a) (rMatrix R 0 0)) =
        pullU R (beadOn (σ ⟨a, ha⟩)) (rMatrix R 0 0) := fun a ha =>
      permAut_pullU_eq R σ _ _ (fun c => by
        unfold placeOn beadOn
        simp only [← Equiv.symm_apply_eq, Fin.ext_iff]) _
    refine ⟨[(σ ⟨2 * d + i, by omega⟩, -e j), (σ ⟨2 * d + i + 1, hfit⟩, -e j)], ?_,
      by simp; omega⟩
    simp only [S, hplace, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      map_zpow, map_mul, ← hon]
    refine Commute.mul_zpow ?_ _
    rw [hon _ hfit, show beadOn (σ ⟨2 * d + i + 1, hfit⟩) =
      placeOn M (σ ⟨2 * d + i + 1, hfit⟩).val from
        funext fun c => by simp [placeOn, beadOn, Fin.ext_iff]]
    exact Subgroup.mem_center_iff.1 (placeOn_twist_mem_center _) _
  have hlen : (List.finRange n).length = n := by simp
  choose f hf1 hf2 using fun j : Fin (List.finRange n).length =>
    key (prefixPerm M ls D.dirs 0 j) ((List.finRange n).get j) (deadAt ls 0 j) (by simp)
  refine ⟨(List.ofFn f).flatten, congrArg _ ?_, ?_⟩
  · rw [List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext hf1))
  · rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
      show List.ofFn (List.sum ∘ List.map Prod.snd ∘ f) =
        List.ofFn fun j => -2 * e ((List.finRange n).get j) from congrArg List.ofFn (funext hf2),
      List.sum_ofFn, ← Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => switchExponent D (b j) j)]
    exact congrArg _ (Fintype.sum_equiv (finCongr hlen) _ _ fun j => by simp [e])

variable (D : ParenthesizedDiagram 1) {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)

/-- **The value at framing zero from the changed diagram.** If the crossings of a knot diagram
join opposite directions, its value at framing zero is the series of the closures of the changed
levels with the bands inserted, joined with the powers of the inverse value at the hump and with
the framing series of minus half the self-writhe of the changed diagram. -/
theorem exists_zeroFramedValue_eq_switched (b : ℕ → Bool)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    (p : Fin 1 → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) :
    ∃ G : Space.Completed R 1,
      (∀ d, (G d : Space R 1) = ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp
        (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
        (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
          (decoratedSteps h (2 * D.maxima) (switchBands R _ D b) D.dirs 0).left.val))) ∧
      zeroFramedValue D Φ = Space.Completed.connectedSum 0
        (framingSeries R (algebraMap ℚ R (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
          Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0) G := by
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures R (D.isBase_pairBelow p hp).comp
    (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
    (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
      (decoratedSteps h (2 * D.maxima) (switchBands R _ D b) D.dirs 0).left.val)
  refine ⟨G, hG, ?_⟩
  obtain ⟨-, l, hl, hsum⟩ := exists_selfTwists_steps_eq D b h
  have hZ : D.combinatorialIntegral Φ = Space.Completed.connectedSum 0
      (framingSeries R (algebraMap ℚ R (((l.map Prod.snd).sum : ℚ) / 2))) G := by
    funext d
    refine Subtype.ext ?_
    rw [combinatorialIntegral_eq_closures_steps D h p hp d, hl, Units.val_mul,
      ← Units.coeHom_apply, ← Units.coeHom_apply, map_list_prod, List.map_map]
    exact closures_component_glue_mul_selfTwists (D.isBase_pairBelow p hp).mem_order_iff
      (D.isBase_pairBelow p hp).nodup_order 0 l (fun x _ => Subsingleton.elim _ _) _ G hG d
  simp only [zeroFramedValue, ParenthesizedDiagram.normalizedCombinatorialIntegral,
    List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [hZ, ← Space.Completed.connectedSum_mul, ← Space.Completed.connectedSum_mul,
    show -(D.selfWrithe 0 : ℚ) / 2 = ((-D.selfWrithe 0 : ℤ) : ℚ) / 2 by push_cast; ring,
    show -((withPos D b).selfWrithe 0 : ℚ) / 2 =
        ((-(withPos D b).selfWrithe 0 : ℤ) : ℚ) / 2 by
      push_cast; ring,
    mul_right_comm, framingSeries_half_add, selfWrithe_withPos D b hopp, hsum]
  congr 3
  push_cast
  ring_nf

/-- **One bead.** On an edge that runs downwards there is a bead, beginning with one, that gives
the value at framing zero from the changed levels with the bands inserted. -/
theorem exists_beads_zeroFramedValue_switched (b : ℕ → Bool)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    (p : Fin 1 → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) {q : Fin (2 * D.maxima)}
    (hq : StrandChord.Plat.isUp q = false) :
    ∃ x : CompletedChordAlgebra R (Fin 1),
      component (ChordAlgebra.degreePart R (Fin 1)) 0 x = 1 ∧
      circleClosure R x =
        framingSeries R (algebraMap ℚ R (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
          Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0 ∧
      ∀ d, (zeroFramedValue D Φ d : Space R 1) =
        ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp
          (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
          (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
            ((decoratedSteps h (2 * D.maxima) (switchBands R _ D b) D.dirs 0).left.val *
              beads (k := 1) (fun _ => q) fun _ => x))) := by
  obtain ⟨G, hG, hZ⟩ := exists_zeroFramedValue_eq_switched D h b hopp p hp
  obtain ⟨x, hx⟩ := exists_circleClosure_eq
    (framingSeries R (algebraMap ℚ R (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
      Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0)
  refine ⟨x, component_zero_of_circleClosure ?_, hx, fun d => ?_⟩
  · rw [hx, Space.Completed.mul_apply_zero, framingSeries_apply_zero,
      Space.Completed.pow_apply_zero (Space.Completed.ringInverse_apply_zero
        (ParenthesizedDiagram.humpValue_apply_zero h.component_zero)), one_mul]
  rw [glue_turn_mul_beads (fun _ => hq), closures_component_mul_beads
    (D.isBase_pairBelow p hp).mem_order_iff (D.isBase_pairBelow p hp).nodup_order
    (fun _ => Subsingleton.elim _ _) _ _ G hG d]
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.foldr_cons, List.foldr_nil]
  rw [hZ, hx]

end SkeinStructure.LoopExpansion

end
