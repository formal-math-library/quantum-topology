/-
The chords of levels with a ring above every changed crossing.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.AxisEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.DecoratedSteps
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.EdgeSkip
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingLevels

/-!
# The chords of levels with rings inserted

Above every crossing that changes its kind a ring round the pair is inserted.  The chords of the
new levels on their edges are the product, level by level, of the element of the ring, cabled to
the pair and the two sides of the ring, and of the chords of the level with the new kind of its
crossing, moved along a map of the old edges that misses the sides of the rings.  The old levels
with a band at every pair give the same product with the bands in the places of the rings.

## Main definitions

* `SkeinStructure.LoopExpansion.bandAbove`: a band above a changed crossing.
* `SkeinStructure.LoopExpansion.bandRing`: the element of a ring round two strands.
* `SkeinStructure.LoopExpansion.KeepsPairs`: a map of places that keeps parities and pairs.

## Main results

* `SkeinStructure.LoopExpansion.exists_insertion`: the chords with the rings and with the bands.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Function (partialInv)
open Kontsevich (Level)
open Kontsevich.Level.Shape

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- Maxima of two runs add. -/
theorem numCaps_append (A B : List Level.Shape) : numCaps (A ++ B) = numCaps A + numCaps B := by
  induction A with
  | nil => simp [numCaps]
  | cons a A ih => cases a <;> simp [numCaps, ih, Nat.add_right_comm]

/-- One more ended pair at the start is one more everywhere. -/
theorem deadAt_succ_start (ls : List Level.Shape) (d j : ℕ) :
    deadAt ls (d + 1) j = deadAt ls d j + 1 := by
  induction ls generalizing d j with
  | nil => rfl
  | cons l ls ih =>
    cases j with
    | zero => rfl
    | succ j =>
      show deadAt ls (l.deadBelow (d + 1)) j = deadAt ls (l.deadBelow d) j + 1
      rw [← ih]
      cases l <;> rfl

/-- Pairs end one by one. -/
theorem le_deadAt (ls : List Level.Shape) (d j : ℕ) : d ≤ deadAt ls d j := by
  induction ls generalizing d j with
  | nil => exact le_rfl
  | cons l ls ih =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_trans (by cases l <;> simp [deadBelow]) (ih (l.deadBelow d) j)

/-- The permutations below a skipped pair. -/
theorem prefixPerm_skipPair {N m : ℕ} (ls : List Level.Shape) (o : List (List Bool)) (d j : ℕ)
    (hd : m ≤ 2 * d) (x : Fin N) :
    prefixPerm (N + 2) ls o (d + 1) j (skipPair m x) = skipPair m (prefixPerm N ls o d j x) := by
  induction ls generalizing o d j x with
  | nil => rfl
  | cons l ls ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have e : l.deadBelow (d + 1) = l.deadBelow d + 1 := by cases l <;> rfl
      show l.stepPerm (N + 2) _ _ (d + 1) (prefixPerm (N + 2) ls o.tail _ j (skipPair m x)) = _
      rw [e, ih _ _ _ (hd.trans (Nat.mul_le_mul_left 2 (by cases l <;> simp [deadBelow]))),
        stepPerm_skipPair l _ _ hd]
      rfl

/-- The maximum and the minimum of a ring leave the other places in their order. -/
theorem cap_cup_skipPair {N : ℕ} (T : FreeMagma Unit) {c : ℕ} (hc : c < T.length)
    (t b t' b' : List Bool) {d : ℕ} (hfit : 2 * d + T.length + 1 ≤ N + 2) (x : Fin N) :
    ((Level.Shape.cap T c (hi := hc)).stepPerm (N + 2) t b d)
        ((Level.Shape.cup T c (hi := hc)).stepPerm (N + 2) t' b' d (skipPair (2 * d) x)) =
      skipPair (2 * d + (T.length - 1)) x := by
  obtain ⟨a1, a2⟩ := width_cap T c hc
  obtain ⟨c1, c2⟩ := width_cup T c hc
  have hT := T.length_pos
  by_cases h1 : x.val < 2 * d
  · have hv := val_skipPair_of_lt h1
    rw [stepPerm_fix t' b' (Or.inl (by omega)), stepPerm_fix t b (Or.inl (by omega))]
    exact Fin.ext (by rw [hv, val_skipPair_of_lt (by omega)])
  have hv := val_skipPair_of_le (Nat.not_lt.1 h1)
  by_cases h2 : 2 * d + (T.length - 1) ≤ x.val
  · rw [stepPerm_fix t' b' (Or.inr (by simp only [deadBelow]; omega)),
      stepPerm_fix t b (Or.inr (by simp only [deadBelow]; omega))]
    exact Fin.ext (by rw [hv, val_skipPair_of_le h2])
  refine Fin.ext ?_
  rw [val_skipPair_of_lt (by omega)]
  by_cases h3 : x.val - 2 * d < c
  · have e := stepPerm_thru (N := N + 2) (l := .cup T c (hi := hc)) t' b' (d := d) (by omega)
      (by simp only [deadBelow]; omega) (p := x.val - 2 * d) (by omega)
      (by simp only [IsCupEnd]; omega) (x := skipPair (2 * d) x)
      (by simp only [deadBelow, thru, if_pos h3]; omega)
    rw [stepPerm_thru (l := .cap T c (hi := hc)) t b (d := d) (by omega)
      (by simp only [deadBelow]; omega) (p := x.val - 2 * d) (by omega) id
      (by simp only [deadBelow, thru, if_pos h3]; omega)]
    omega
  · have e := stepPerm_thru (N := N + 2) (l := .cup T c (hi := hc)) t' b' (d := d) (by omega)
      (by simp only [deadBelow]; omega) (p := x.val - 2 * d + 2) (by omega)
      (by simp only [IsCupEnd]; omega) (x := skipPair (2 * d) x)
      (by simp only [deadBelow, thru]; rw [if_neg (by omega)]; omega)
    rw [stepPerm_thru (l := .cap T c (hi := hc)) t b (d := d) (by omega)
      (by simp only [deadBelow]; omega) (p := x.val - 2 * d) (by omega) id
      (by simp only [deadBelow, thru, if_neg h3]; omega)]
    omega

/-- A map of places keeps parities and pairs. -/
structure KeepsPairs {N N' : ℕ} (φ : Fin N → Fin N') : Prop where
  /-- The parity stays. -/
  parity : ∀ x, (φ x).val % 2 = x.val % 2
  /-- The two places of a pair go to those of a pair. -/
  pair : ∀ x y, x.val / 2 = y.val / 2 → (φ x).val / 2 = (φ y).val / 2

/-- Pairs are kept twice. -/
theorem KeepsPairs.comp {N N' N'' : ℕ} {g : Fin N' → Fin N''} {f : Fin N → Fin N'}
    (hg : KeepsPairs g) (hf : KeepsPairs f) : KeepsPairs (g ∘ f) :=
  ⟨fun x => (hg.parity _).trans (hf.parity x), fun x y h => hg.pair _ _ (hf.pair x y h)⟩

/-- Skipping a pair keeps pairs. -/
theorem keepsPairs_skipPair {N m : ℕ} (hm : m % 2 = 0) :
    KeepsPairs (skipPair (N := N) m) := by
  refine ⟨fun x => ?_, fun x y h => ?_⟩ <;> simp only [skipPair] <;> split_ifs <;> omega

variable {R : Type*} [CommRing R]

/-- An element moved by a permutation that fits two maps. -/
theorem permAut_pullU_of_fits {N N' : ℕ} {φ χ : Fin N → Fin N'} (hφ : φ.Injective)
    (hχ : χ.Injective) {π : Equiv.Perm (Fin N)} {π' : Equiv.Perm (Fin N')}
    (h : ∀ x, π' (χ x) = φ (π x)) (z : (CompletedChordAlgebra R (Fin N))ˣ) :
    permAut R (Fin N') π' (pullU R (partialInv χ) z) =
      pullU R (partialInv φ) (permAut R (Fin N) π z) := by
  rw [permAut_pullU_partialInv hχ, permAut_apply R π,
    show (fun a => some (π.symm a)) = partialInv (π : Fin N → Fin N) from
      funext fun a => (partialInv_equiv π a).symm,
    pullU_partialInv_partialInv π.injective hφ]
  exact congrArg (fun f => pullU R (partialInv f) z) (funext h)

/-- A band cabled to the pair of a changed crossing, above it. -/
def bandAbove (N : ℕ) (b : Bool) (l : Level.Shape) (x : (CompletedChordAlgebra R (Fin 1))ˣ)
    (d : ℕ) : (CompletedChordAlgebra R (Fin N))ˣ :=
  (changedPlace b l).elim 1 fun i =>
    pullU R (BraidRep.pair N (2 * d + i)) (pullU R (fun _ : Fin 2 => some 0) x)

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)

/-- The element of a ring round two strands, on these and the two sides of the ring. -/
def bandRing : (CompletedChordAlgebra R (Fin 4))ˣ :=
  pullU R ![some 0, some 0, some 1, some 2] (ringElement h true)

/-- The element of the ring on four neighbouring places. -/
theorem pullU_cable_eq {N s : ℕ} (g : Fin 4 → Fin N) (hg : ∀ r, (g r).val = s + r.val) :
    pullU R (cable N s (s + 2) (s + 2 + 1) (s + 2 + 2)) (ringElement h true) =
      pullU R (partialInv g) (bandRing h) := by
  have hinj : g.Injective := fun a b e => Fin.ext (by have := hg a; rw [e, hg b] at this; omega)
  refine pullU_eq_pullU_partialInv hinj (fun r => ?_) (fun y hy => ?_) _
  · simp only [cable, hg]
    fin_cases r <;> simp
  · have hy' : ∀ r : Fin 4, y.val ≠ s + r.val := fun r e =>
      hy ⟨r, Fin.ext (by rw [hg, e])⟩
    have h0 := hy' 0
    have h1 := hy' 1
    have h2 := hy' 2
    have h3 := hy' 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl] at h0 h1 h2 h3
    simp only [cable]
    split_ifs <;> first | rfl | omega

omit [Algebra ℚ R] in
/-- The pair of strands on two neighbouring places. -/
theorem pullU_pair_eq {N s : ℕ} (g : Fin 2 → Fin N) (hg : ∀ r, (g r).val = s + r.val)
    (z : (CompletedChordAlgebra R (Fin 2))ˣ) :
    pullU R (BraidRep.pair N s) z = pullU R (partialInv g) z := by
  have hinj : g.Injective := fun a b e => Fin.ext (by have := hg a; rw [e, hg b] at this; omega)
  refine (pullU_eq_pullU_partialInv hinj (f := some) (fun r => ?_) (fun y hy => ?_) z).trans
    (by rw [pullU_some])
  · simp only [BraidRep.pair, hg]
    fin_cases r <;> simp
  · have hy' : ∀ r : Fin 2, y.val ≠ s + r.val := fun r e =>
      hy ⟨r, Fin.ext (by rw [hg, e])⟩
    have h0 := hy' 0
    have h1 := hy' 1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    simp only [BraidRep.pair]
    split_ifs <;> first | rfl | omega

/-- The rings add maxima. -/
theorem numCaps_le_ringed (ls : List Level.Shape) : ∀ f : ℕ → Bool,
    numCaps ls ≤ numCaps (ls.mapIdx fun j l => ringedShapes (f j) l).flatten := by
  induction ls with
  | nil => exact fun _ => le_rfl
  | cons l ls ih =>
    intro f
    rw [List.mapIdx_cons, List.flatten_cons, numCaps_append,
      show l :: ls = [l] ++ ls from rfl, numCaps_append]
    refine Nat.add_le_add ?_ (ih fun j => f (j + 1))
    obtain ⟨pre, e⟩ := exists_ringedShapes_eq (f 0) l
    rw [e, numCaps_append]
    cases l <;> simp [numCaps, shapeWithPos]

/-- A ring ends one pair. -/
theorem deadAt_ringPairShapes (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (d : ℕ) :
    (ringPairShapes t i hi).length = 14 ∧
      deadAt (ringPairShapes t i hi) d (ringPairShapes t i hi).length = d + 1 ∧
      numCaps (ringPairShapes t i hi) = 1 := by
  obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, hM, e⟩ := ringPairShapes_eq t i hi
  have hMd : ∀ n d, (M n).deadBelow d = d := fun n d => by
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    rfl
  have hMc : ∀ n l, numCaps (M n :: l) = numCaps l := fun n l => by
    obtain ⟨rev, u, k, A, B, C, hk, em, -⟩ := hM n
    rw [em]
    rfl
  rw [e]
  exact ⟨rfl, by simp only [deadAt, List.length_cons, List.length_nil, hMd]; rfl,
    by simp [numCaps, hMc]⟩

/-- **The chords with rings and with bands.**  For levels, kinds of crossings and directions that
agree on the old cuts, the chords with rings are a product, level by level, of rings `Y` and of
chords `w` moved along a map `φ`, and the old levels with bands give the product of the bands `X`
and of `w`. -/
theorem exists_insertion : ∀ (ls : List Level.Shape) (f : ℕ → Bool) (o o' : List (List Bool))
    (d : ℕ) (w₀ : NonAssocWord Unit) {N N' : ℕ}, Chained ls w₀ →
    2 * d + w₀.length + 2 * numCaps ls ≤ N →
    N' + 2 * numCaps ls = N + 2 * numCaps (ls.mapIdx fun j l => ringedShapes (f j) l).flatten →
    (∀ j ≤ ls.length,
      o'.getD ((ls.mapIdx fun j l => ringedShapes (f j) l).take j).flatten.length [] =
        o.getD j []) →
    ∃ φ ψ : Fin N → Fin N', φ.Injective ∧ ψ.Injective ∧
      (∀ x : Fin N, x.val < 2 * d + w₀.length → (φ x).val = x.val) ∧
      KeepsPairs φ ∧ KeepsPairs ψ ∧
      (∀ y, (steps h N' (ls.mapIdx fun j l => ringedShapes (f j) l).flatten o' d).right (ψ y) =
        φ ((steps h N (ls.mapIdx fun j l => shapeWithPos (f j) l) o d).right y)) ∧
      ∃ (w : ℕ → (CompletedChordAlgebra R (Fin N))ˣ)
        (Y : ℕ → (CompletedChordAlgebra R (Fin N'))ˣ)
        (X : ℕ → (CompletedChordAlgebra R (Fin 1))ˣ → (CompletedChordAlgebra R (Fin N))ˣ),
        (steps h N' (ls.mapIdx fun j l => ringedShapes (f j) l).flatten o' d).left =
          ((List.range ls.length).map fun j => Y j * pullU R (partialInv φ) (w j)).prod ∧
        (∀ x : ℕ → (CompletedChordAlgebra R (Fin 1))ˣ,
          (decoratedSteps h N
            (ls.mapIdx fun j l => (shapeWithPos (f j) l, bandAbove N (f j) l (x j))) o d).left =
            ((List.range ls.length).map fun j => X j (x j) * w j).prod) ∧
        (∀ j (hj : j < ls.length), changedPlace (f j) ls[j] = none →
          Y j = 1 ∧ ∀ z, X j z = 1) ∧
        (∀ j (hj : j < ls.length) i, changedPlace (f j) ls[j] = some i →
          ∃ (e : Fin 4 → Fin N') (e₀ : Fin 2 → Fin N), e.Injective ∧ e₀.Injective ∧
            φ (e₀ 0) = e 0 ∧ φ (e₀ 1) = e 1 ∧ e 2 ∉ Set.range φ ∧ e 3 ∉ Set.range φ ∧
            (∀ r : Fin 2, ∃ z : Fin N',
              z.val = 2 * deadAt (ls.mapIdx fun j l => ringedShapes (f j) l).flatten d
                  (((ls.mapIdx fun j l => ringedShapes (f j) l).take j).flatten.length + 1) +
                i + 2 + r.val ∧
              prefixPerm N' (ls.mapIdx fun j l => ringedShapes (f j) l).flatten o' d
                  (((ls.mapIdx fun j l => ringedShapes (f j) l).take j).flatten.length + 1) z =
                e ⟨2 + r.val, by omega⟩) ∧
            Y j = pullU R (partialInv e) (bandRing h) ∧
            ∀ z, X j z = pullU R (partialInv e₀) (pullU R (fun _ : Fin 2 => some 0) z)) := by
  intro ls
  induction ls with
  | nil =>
    intro f o o' d w₀ N N' _ _ hNN' _
    obtain rfl : N' = N := by simp [numCaps] at hNN'; omega
    exact ⟨id, id, Function.injective_id, Function.injective_id, fun _ _ => rfl,
      ⟨fun _ => rfl, fun _ _ h => h⟩, ⟨fun _ => rfl, fun _ _ h => h⟩, fun _ => rfl,
      fun _ => 1, fun _ => 1, fun _ _ => 1, rfl, fun _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons l ls ih =>
    intro f o o' d w₀ N N' hc hN hNN' ho
    have heven := (valid_events _ o d w₀ hc).1
    obtain ⟨rfl, hc'⟩ := hc
    have hbal : 2 * l.deadBelow d + l.below.length + 2 * numCaps ls =
        2 * d + l.above.length + 2 * numCaps (l :: ls) := by
      cases l with
      | @crossing pos t i hp =>
        obtain ⟨e1, e2⟩ := width_crossing pos t i hp
        simp only [deadBelow, numCaps]; omega
      | @cap t i hp =>
        obtain ⟨e1, e2⟩ := width_cap t i hp
        have := t.length_pos
        simp only [deadBelow, numCaps]; omega
      | @cup t i hp =>
        obtain ⟨e1, e2⟩ := width_cup t i hp
        simp only [deadBelow, numCaps]; omega
      | @move rev t i A B C hp =>
        obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
        simp only [deadBelow, numCaps]; omega
    have hls := numCaps_le_ringed ls fun j => f (j + 1)
    have hoff : ∀ j, (((l :: ls).mapIdx fun j l => ringedShapes (f j) l).take (j + 1)).flatten =
        ringedShapes (f 0) l ++
          ((ls.mapIdx fun j l => ringedShapes (f (j + 1)) l).take j).flatten := fun j => by
      rw [List.mapIdx_cons, List.take_succ_cons, List.flatten_cons]
    have hmapw : (l :: ls).mapIdx (fun j l => shapeWithPos (f j) l) =
        shapeWithPos (f 0) l :: ls.mapIdx (fun j l => shapeWithPos (f (j + 1)) l) :=
      List.mapIdx_cons
    rw [List.mapIdx_cons, List.flatten_cons] at hNN' ⊢
    rw [hmapw]
    simp only [List.mapIdx_cons] at hoff
    rcases hcp : changedPlace (f 0) l with _ | i
    · -- a level that stays
      obtain ⟨hr, hl⟩ := eq_of_changedPlace_eq_none hcp
      simp only [hr, hl, List.cons_append, List.nil_append] at hNN' hoff ⊢
      have ho₀ : o'.headI = o.headI := by
        rw [headI_eq_getD, headI_eq_getD]
        simpa using ho 0 (Nat.zero_le _)
      have hcaps : ∀ L, numCaps (l :: L) = numCaps [l] + numCaps L := fun L =>
        numCaps_append [l] L
      have hc₁ := hcaps ls
      have hc₂ := hcaps (ls.mapIdx fun i l => ringedShapes (f (i + 1)) l).flatten
      obtain ⟨φ, ψ, hφ, hψ, hfix, hkφ, hkψ, hright, w, Y, X, hbig, hsmall, hnone, hsome⟩ :=
        ih (fun j => f (j + 1)) o.tail o'.tail (l.deadBelow d) l.below (N := N) (N' := N') hc'
          (by omega) (by omega) fun j hj => by
            rw [getD_tail, getD_tail, ← ho (j + 1) (by simpa using hj)]
            simp [hr]
      have ho₁ : o'.tail.headI = o.tail.headI := by
        rw [headI_eq_getD, headI_eq_getD, getD_tail, getD_tail]
        have := ho 1 (by simp)
        simpa [hr] using this
      have hcar := carries_stepEl_of_fix h hφ hfix (by omega) l
        (t := o.headI) (b := o.tail.headI) (t' := o'.headI) (b' := o'.tail.headI) (d := d)
        (by omega) le_rfl (by rw [ho₀, ho₁])
      set π := (l.stepEl h N o.headI o.tail.headI d).right with hπ
      set π' := (l.stepEl h N' o'.headI o'.tail.headI d).right with hπ'
      refine ⟨φ, ψ, hφ, hψ, fun x hx => hfix x (by omega), hkφ, hkψ, fun y => ?_,
        fun j => match j with
          | 0 => (l.stepEl h N o.headI o.tail.headI d).left
          | j + 1 => permAut R (Fin N) π (w j),
        fun j => match j with
          | 0 => 1
          | j + 1 => permAut R (Fin N') π' (Y j),
        fun j z => match j with
          | 0 => 1
          | j + 1 => permAut R (Fin N) π (X j z), ?_, fun x => ?_, fun j hj hn => ?_,
        fun j hj i hi => ?_⟩
      · simp only [steps, mul_right, Equiv.Perm.mul_apply, hright, hcar.right_apply]
      · rw [steps, mul_left, hbig, hcar.left_eq, List.length_cons, List.range_succ_eq_map,
          List.map_cons, List.prod_cons, one_mul, map_list_prod, List.map_map, List.map_map]
        refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun j _ => ?_))
        simp only [Function.comp_apply, map_mul]
        rw [permAut_pullU_of_fits hφ hφ hcar.right_apply]
      · have hb : bandAbove N (f 0) l (x 0) d = 1 := by simp [bandAbove, hcp]
        rw [List.mapIdx_cons, decoratedSteps]
        dsimp only
        rw [hl, hb, map_one, one_mul, mul_left,
          hsmall fun j => x (j + 1), List.length_cons, List.range_succ_eq_map,
          List.map_cons, List.prod_cons, one_mul, map_list_prod, List.map_map, List.map_map]
        refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun j _ => ?_))
        simp only [Function.comp_apply, map_mul]
        rfl
      · rcases j with _ | j
        · exact ⟨rfl, fun _ => rfl⟩
        · obtain ⟨h1, h2⟩ := hnone j (by simpa using hj) (by simpa using hn)
          simp [h1, h2]
      · rcases j with _ | j
        · simp [hcp] at hi
        · obtain ⟨e, e₀, he, he₀, h0, h1, h2, h3, hz, hY, hX⟩ :=
            hsome j (by simpa using hj) i (by simpa using hi)
          have hnot : ∀ r, e r ∉ Set.range φ → π' (e r) ∉ Set.range φ := by
            rintro r hr' ⟨x, hx⟩
            refine hr' ⟨π.symm x, π'.injective ?_⟩
            rw [hcar.right_apply, Equiv.apply_symm_apply, hx]
          refine ⟨π' ∘ e, π ∘ e₀, π'.injective.comp he, π.injective.comp he₀,
            by rw [Function.comp_apply, Function.comp_apply, ← h0, hcar.right_apply],
            by rw [Function.comp_apply, Function.comp_apply, ← h1, hcar.right_apply],
            hnot 2 h2, hnot 3 h3, fun r => ?_, ?_, fun z => ?_⟩
          · obtain ⟨z, hz1, hz2⟩ := hz r
            refine ⟨z, ?_, ?_⟩
            · rw [hz1, hoff, List.length_cons]
              rfl
            · rw [hoff, List.length_cons, Function.comp_apply, ← hz2, hπ']
              simp [stepEl, prefixPerm]
          · show permAut R (Fin N') π' (Y j) = _
            rw [hY, permAut_pullU_partialInv he]
          · show permAut R (Fin N) π (X j z) = _
            rw [hX, permAut_pullU_partialInv he₀]
    · -- a crossing with a ring above it
      obtain ⟨pos, t, hi, rfl, -, hwp, hr⟩ := exists_of_changedPlace_eq_some hcp
      obtain ⟨h14, hdead, hcaps⟩ := deadAt_ringPairShapes t i hi d
      obtain ⟨e1, e2⟩ := width_crossing pos t i hi
      have hP : (FreeMagma.of () * FreeMagma.of () : FreeMagma Unit).length = 2 := rfl
      rw [hr, List.append_assoc, List.singleton_append] at hNN' ⊢
      rw [hwp]
      simp only [hr, List.append_assoc, List.singleton_append] at hoff
      set cr : Level.Shape := .crossing (f 0) t i (hi := hi) with hcr
      set rest := (ls.mapIdx fun j l => ringedShapes (f (j + 1)) l).flatten with hrest
      set block := ringPairShapes t i hi with hblock
      have hN' : N' + 2 * numCaps (Level.Shape.crossing pos t i (hi := hi) :: ls) =
          N + 2 * (1 + numCaps rest) := by
        rw [hNN', numCaps_append, hcaps]
        rfl
      simp only [numCaps] at hN'
      obtain ⟨M, rfl⟩ : ∃ M, N' = M + 2 := ⟨N' - 2, by omega⟩
      obtain ⟨φ, ψ, hφ, hψ, hfix, hkφ, hkψ, hright, w, Y, X, hbig, hsmall, hnone, hsome⟩ :=
        ih (fun j => f (j + 1)) o.tail ((o'.drop block.length).tail) d
          (Level.Shape.crossing pos t i (hi := hi)).below (N := N) (N' := M) hc'
          (by simp only [deadBelow, numCaps] at hbal hN ⊢; omega) (by rw [← hrest]; omega)
              fun j hj => by
            rw [getD_tail, getD_tail, ← ho (j + 1) (by simpa using hj), List.mapIdx_cons,
              List.take_succ_cons, List.flatten_cons, hr]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_append,
              List.length_singleton]
            congr 2
            omega
      rw [← hrest] at hright hbig hsome
      have hfix' : ∀ x : Fin N, x.val < 2 * d + (t.length + 1) → (φ x).val = x.val :=
        fun x hx => hfix x (by omega)
      have hBN : 2 * d + t.length + 1 ≤ N := by simp only [numCaps] at hN; omega
      have hNM : N ≤ M := by
        simpa using Fintype.card_le_of_injective φ hφ
      have hcar := carries_stepEl_of_fix h hφ hfix' (m := 2 * d + (t.length + 1))
        (t := o.headI) (b := o.tail.headI) (t' := (o'.drop block.length).headI)
        (b' := (o'.drop block.length).tail.headI) (d := d) (by omega) cr
        (by rw [hcr]; have := (width_crossing (f 0) t i hi).1; omega)
        (by rw [hcr]; have := (width_crossing (f 0) t i hi).2; simp only [deadBelow]; omega) rfl
      have hsk := carries_steps_skipPair h (N := M) (m := 2 * d) (cr :: rest)
        (o'.drop block.length) d le_rfl
      have hblockEq := steps_ringBundleShapes (R := R) h true
        (FreeMagma.of () * FreeMagma.of () : FreeMagma Unit) t i hi o' d (N := M + 2)
        (by rw [hP]; omega)
      simp only [hP, Nat.add_assoc] at hblockEq
      generalize hcapP : stepPerm (M + 2)
        (Level.Shape.cap (graftLeaf ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) t i)
          (i + 2) (hi := leaf_lt_ringTree (FreeMagma.of () * FreeMagma.of ()) t hi)) o'.headI
              o'.tail.headI d = capP at hblockEq
      generalize hcupP : stepPerm (M + 2)
        (Level.Shape.cup (graftLeaf ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) t i)
          (i + 2) (hi := leaf_lt_ringTree (FreeMagma.of () * FreeMagma.of ()) t hi)) _ _ d =
              cupP at hblockEq
      set T := graftLeaf ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of () :
        FreeMagma Unit) t i with hTdef
      have hT : T.length = t.length + 2 := by
        have := length_graftLeaf ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of () :
          FreeMagma Unit) t hi
        have h3 : ((FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of () :
          FreeMagma Unit).length = 3 := rfl
        rw [h3, ← hTdef] at this
        omega
      obtain ⟨a1, a2⟩ :=
          width_cap T (i + 2) (leaf_lt_ringTree (FreeMagma.of () * FreeMagma.of ()) t hi)
      set B := 2 * d + (t.length + 1) with hB
      have hπ : ∀ x, capP (cupP (skipPair (2 * d) x)) = skipPair B x := fun x => by
        rw [← hcapP, ← hcupP]
        refine (cap_cup_skipPair T _ _ _ _ _ (by omega) x).trans ?_
        rw [show 2 * d + (T.length - 1) = B by omega]
      have hRleft : (steps h (M + 2) block o' d).right = capP * cupP := by
        rw [hblock, ringPairShapes, hblockEq]
        simp only [mul_right, right_inl, right_inr, mul_one]
      set g : Fin 4 → Fin (M + 2) := fun r => ⟨2 * d + i + r.val, by omega⟩ with hg
      have hginj : g.Injective := fun a b e => Fin.ext (by simpa [hg] using e)
      have hcapfix : ∀ p, p < i + 2 → ∀ y : Fin (M + 2), y.val = 2 * d + p →
          (capP y).val = 2 * d + p := fun p hp y hy => by
        rw [← hcapP]
        exact stepPerm_thru (l := .cap T (i + 2) (hi := show i + 2 < T.length by omega)) _ _
          (by omega) (by simp only [deadBelow]; omega) (by omega) id
          (by simpa [deadBelow, thru, hp] using hy)
      have hcapnew : ∀ y : Fin (M + 2), 2 * d + i + 2 ≤ y.val → y.val ≤ 2 * d + i + 3 →
          (capP y).val = B ∨ (capP y).val = B + 1 := fun y h1 h2 => by
        rw [← hcapP]
        have hc2 : i + 2 < T.length := by omega
        have e := stepPerm_cap (N := M + 2) T hc2 o'.headI o'.tail.headI
          (d := d) (by omega) (x := y)
        rcases (show y.val = 2 * d + (i + 2) ∨ y.val = 2 * d + (i + 2) + 1 by omega) with hy | hy
        · rw [e.1 hy]; split_ifs <;> omega
        · rw [e.2 hy]; split_ifs <;> omega
      have hnotskip : ∀ y : Fin (M + 2), 2 * d + i + 2 ≤ y.val → y.val ≤ 2 * d + i + 3 →
          ∀ x : Fin M, skipPair B x ≠ capP y := fun y h1 h2 x e => by
        have := congrArg Fin.val e
        simp only [skipPair] at this
        rcases hcapnew y h1 h2 with hy | hy <;> rw [hy] at this <;> split_ifs at this <;> omega
      have hYblock : (steps h (M + 2) block o' d).left =
          pullU R (partialInv (capP ∘ g)) (bandRing h) := by
        rw [hblock, ringPairShapes, hblockEq]
        simp only [mul_left, left_inl, left_inr, right_inr, map_one, mul_one, one_mul]
        rw [← permAut_pullU_partialInv hginj, ← pullU_cable_eq h g (s := 2 * d + i) fun r => rfl]
        simp only [Nat.add_assoc]
      set π := (cr.stepEl h N o.headI o.tail.headI d).right with hπdef
      set π' := (cr.stepEl h M (o'.drop block.length).headI
        (o'.drop block.length).tail.headI d).right with hπ'def
      have hskφ : (skipPair B ∘ φ).Injective := (skipPair_injective B).comp hφ
      refine ⟨skipPair B ∘ φ, skipPair (2 * d) ∘ ψ, hskφ, (skipPair_injective _).comp hψ,
        fun x hx => ?_, (keepsPairs_skipPair (by omega)).comp hkφ,
        (keepsPairs_skipPair (by omega)).comp hkψ, fun y => ?_,
        fun j => match j with
          | 0 => (cr.stepEl h N o.headI o.tail.headI d).left
          | j + 1 => permAut R (Fin N) π (w j),
        fun j => match j with
          | 0 => pullU R (partialInv (capP ∘ g)) (bandRing h)
          | j + 1 => pullU R (partialInv (skipPair B)) (permAut R (Fin M) π' (Y j)),
        fun j z => match j with
          | 0 => pullU R (BraidRep.pair N (2 * d + i)) (pullU R (fun _ : Fin 2 => some 0) z)
          | j + 1 => permAut R (Fin N) π (X j z), ?_, fun x => ?_, fun j hj hn => ?_,
        fun j hj i' hi' => ?_⟩
      · rw [Function.comp_apply, val_skipPair_of_lt (by rw [hfix x (by omega)]; omega),
          hfix x (by omega)]
      · rw [steps_append, mul_right, Equiv.Perm.mul_apply, hRleft, hdead, Equiv.Perm.mul_apply,
          Function.comp_apply, hsk.right_apply, hπ, Function.comp_apply]
        simp only [steps, mul_right, Equiv.Perm.mul_apply]
        rw [show cr.deadBelow d = d from rfl, hright, hcar.right_apply]
      · rw [steps_append, mul_left, hRleft, hdead, hYblock, hsk.left_eq,
          permAut_pullU_of_fits (skipPair_injective B) (skipPair_injective _)
            (π := 1) (π' := capP * cupP) (fun x => hπ x), map_one, MulAut.one_apply,
          List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons, mul_assoc]
        refine congrArg (_ * ·) ?_
        rw [steps, mul_left, map_mul, hcar.left_eq,
          pullU_partialInv_partialInv hφ (skipPair_injective B)]
        refine congrArg (_ * ·) ?_
        rw [show cr.deadBelow d = d from rfl, hbig, map_list_prod, map_list_prod, List.map_map,
            List.map_map, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp_apply, map_mul]
        rw [permAut_pullU_of_fits hφ hφ hcar.right_apply,
          pullU_partialInv_partialInv hφ (skipPair_injective B)]
      · have hb : bandAbove N (f 0) (Level.Shape.crossing pos t i (hi := hi)) (x 0) d =
            pullU R (BraidRep.pair N (2 * d + i)) (pullU R (fun _ : Fin 2 => some 0) (x 0)) := by
          simp [bandAbove, hcp]
        rw [List.mapIdx_cons, decoratedSteps]
        dsimp only
        rw [hwp, hb, mul_left, mul_left, left_inl, right_inl,
          map_one, MulAut.one_apply, mul_right, right_inl, one_mul,
          show (Level.Shape.crossing (f 0) t i (hi := hi)).deadBelow d = d from rfl,
          hsmall fun j => x (j + 1), List.length_cons, List.range_succ_eq_map,
          List.map_cons, List.prod_cons, map_list_prod, List.map_map, List.map_map]
        refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun j _ => ?_))
        simp only [Function.comp_apply, map_mul]
        rfl
      · rcases j with _ | j
        · simp [hcp] at hn
        · obtain ⟨h1, h2⟩ := hnone j (by simpa using hj) (by simpa using hn)
          simp [h1, h2]
      · rcases j with _ | j
        · obtain rfl : i = i' := by simpa [hcp] using hi'
          refine ⟨capP ∘ g, fun r => ⟨2 * d + i + r.val, by omega⟩, capP.injective.comp hginj,
            fun a b e => Fin.ext (by simpa using e), ?_, ?_, ?_, ?_, fun r => ?_, rfl, fun z => ?_⟩
          · refine Fin.ext ?_
            have hv : (⟨2 * d + i + 0, by omega⟩ : Fin N).val < B := by simp only; omega
            show (skipPair B (φ ⟨2 * d + i + 0, by omega⟩)).val = (capP (g 0)).val
            rw [val_skipPair_of_lt (by rw [hfix _ (by simp only; omega)]; exact hv),
              hfix _ (by simp only; omega), hcapfix i (by omega) (g 0) (by simp [hg])]
            rfl
          · refine Fin.ext ?_
            show (skipPair B (φ ⟨2 * d + i + 1, by omega⟩)).val = (capP (g 1)).val
            rw [val_skipPair_of_lt (by rw [hfix _ (by simp only; omega)]; simp only; omega),
              hfix _ (by simp only; omega), hcapfix (i + 1) (by omega) (g 1) (by simp [hg]; omega)]
            simp only; omega
          · rintro ⟨x, hx⟩
            exact hnotskip (g 2) (by simp [hg]) (by simp [hg]) (φ x) hx
          · rintro ⟨x, hx⟩
            exact hnotskip (g 3) (by simp [hg]) (by simp [hg]) (φ x) hx
          · have hd1 : deadAt (block ++ cr :: rest) d 1 = d := by
              rw [hblock, ringPairShapes, ringBundleShapes]
              rfl
            refine ⟨g ⟨2 + r.val, by omega⟩, ?_, ?_⟩
            · simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add, hd1, hg]
              omega
            · simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
                Function.comp_apply]
              rw [← hcapP, hblock, ringPairShapes, ringBundleShapes, List.cons_append]
              simp only [prefixPerm, Equiv.Perm.mul_apply]
              rw [prefixPerm_zero]
              rfl
          · show pullU R (BraidRep.pair N (2 * d + i)) _ = _
            exact pullU_pair_eq (fun r : Fin 2 => (⟨2 * d + i + r.val, by omega⟩ : Fin N))
              (fun _ => rfl) _
        · obtain ⟨e, e₀, he, he₀, h0, h1, h2, h3, hz, hY, hX⟩ :=
            hsome j (by simpa using hj) i' (by simpa using hi')
          have hnot : ∀ r, e r ∉ Set.range φ →
              skipPair B (π' (e r)) ∉ Set.range (skipPair B ∘ φ) := by
            rintro r hr' ⟨x, hx⟩
            refine hr' ⟨π.symm x, π'.injective ?_⟩
            rw [hcar.right_apply, Equiv.apply_symm_apply, skipPair_injective B hx]
          refine ⟨skipPair B ∘ π' ∘ e, π ∘ e₀,
            (skipPair_injective B).comp (π'.injective.comp he), π.injective.comp he₀,
            show skipPair B (φ (π (e₀ 0))) = skipPair B (π' (e 0)) by rw [← h0, hcar.right_apply],
            show skipPair B (φ (π (e₀ 1))) = skipPair B (π' (e 1)) by rw [← h1, hcar.right_apply],
            hnot 2 h2, hnot 3 h3, fun r => ?_, ?_, fun z => ?_⟩
          · obtain ⟨z, hz1, hz2⟩ := hz r
            set off := ((ls.mapIdx fun j l => ringedShapes (f (j + 1)) l).take j).flatten.length
              with hoffdef
            have hlen : ((List.take (j + 1) ((block ++ [cr]) ::
                  ls.mapIdx fun j l => ringedShapes (f (j + 1)) l))).flatten.length + 1 =
                block.length + (off + 1 + 1) := by
              rw [List.take_succ_cons, List.flatten_cons]
              simp only [List.length_append, List.length_singleton, ← hoffdef]
              omega
            have hdeadz : deadAt (block ++ cr :: rest) d (block.length + (off + 1 + 1)) =
                deadAt rest d (off + 1) + 1 := by
              rw [deadAt_append_add, hdead, deadAt_succ_start]
              rfl
            refine ⟨skipPair (2 * d) z, ?_, ?_⟩
            · rw [hlen, hdeadz, val_skipPair_of_le (by
                have := le_deadAt rest d (off + 1)
                omega), hz1]
              omega
            · rw [hlen, prefixPerm_append_add, hdead, ← right_steps_eq h, hRleft,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, prefixPerm_skipPair _ _ _ _ le_rfl,
                hπ, Function.comp_apply, Function.comp_apply, ← hz2, hπ'def]
              simp [stepEl, prefixPerm, hcr, deadBelow]
          · show pullU R (partialInv (skipPair B)) (permAut R (Fin M) π' (Y j)) = _
            rw [hY, permAut_pullU_partialInv he,
              pullU_partialInv_partialInv (π'.injective.comp he) (skipPair_injective B)]
          · show permAut R (Fin N) π (X j z) = _
            rw [hX, permAut_pullU_partialInv he₀]

end SkeinStructure.LoopExpansion

end
