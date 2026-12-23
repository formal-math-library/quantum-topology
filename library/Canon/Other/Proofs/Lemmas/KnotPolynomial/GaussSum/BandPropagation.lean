import Canon.Other.Proofs.Lemmas.Knot.Cable.BandRegions
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.CableCellForm

/-!
# Functions orthogonal to the middle of a band

A function of the points of a cable that pairs to zero with the middle of a band, up to
multipliers where the band crosses itself, has one jump across the band at all unshaded middle
points of a visit. From visit to visit the jump changes sign as often as the band passes under
an odd number of parallels; when this happens an odd number of times in all, the jump is zero.
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

variable (j : D.Component → ℕ) (i : D.Component)

/-- The difference across the band at a place of a visit. -/
def bandJump {F : Type*} [Sub F] (G : Fin D.numCrossings × ℕ × ℕ → F)
    (v : Fin D.numCrossings × Bool) (q : ℕ) : F :=
  G (D.framePoint j v 0 q) - G (D.framePoint j v 2 q)

/-- The difference along the band across each of its crossings with itself. -/
def armJump : (Fin D.numCrossings × ℕ × ℕ → ZMod 3) →ₗ[ZMod 3] (Fin D.numCrossings → ZMod 3) where
  toFun H c := H (c, 1, upperLevel j c 1 - 1) - H (c, 1, upperLevel j c 1 + 1)
  map_add' H H' := funext fun c => by simp only [Pi.add_apply]; ring
  map_smul' r H := funext fun c => by simp [mul_sub]

/-- The difference across the band, less the multiplier where the band passes under itself. -/
def correctedJump (lam : Fin D.numCrossings → ZMod 3)
    (G : Fin D.numCrossings × ℕ × ℕ → ZMod 3) (v : Fin D.numCrossings × Bool) (q : ℕ) : ZMod 3 :=
  bandJump j G v q -
    if v.2 = false ∧ v.1 ∈ selfCrossings i ∧ q = upperLevel j v.1 1 then lam v.1 else 0

/-- A function with no jump across the band, the places where it passes under itself excepted. -/
def IsBandConstant {F : Type*} (G : Fin D.numCrossings × ℕ × ℕ → F) : Prop :=
  ∀ c, (D.componentAt (c, false) = i → ∀ Y ≤ D.strandCopies j (c, true),
      (D.componentAt (c, true) = i → Y ≠ upperLevel j c 1) → G (c, 0, Y) = G (c, 2, Y)) ∧
    (D.componentAt (c, true) = i → ∀ X ≤ D.strandCopies j (c, false),
      G (c, X, upperLevel j c 0) = G (c, X, upperLevel j c 2))

/-- The sign of a visit: `1` when it passes under, `-1` when over. -/
def passSign (v : Fin D.numCrossings × Bool) : ZMod 3 := if v.2 then -1 else 1

variable {j i}

theorem passSign_mul_self (v : Fin D.numCrossings × Bool) : passSign v * passSign v = 1 := by
  unfold passSign; split_ifs <;> simp

variable {hj : ∀ x, 0 < j x} {s : (D.cable j).Shading}

/-- The shading alternates along and across each visit. -/
theorem pointShaded_framePoint (hD : D.IsPlanar) (v : Fin D.numCrossings × Bool) {g q : ℕ}
    (hg : g ≤ D.strandCopies j v) (hq : q ≤ D.crossedCopies j v) :
    pointShaded hj s (D.framePoint j v g q) =
      xor (pointShaded hj s (D.framePoint j v 0 0)) (decide (Odd (g + q))) := by
  obtain ⟨h1, h2⟩ := framePoint_le v hg hq
  obtain ⟨h3, h4⟩ := framePoint_le (j := j) v (Nat.zero_le _) (Nat.zero_le _)
  have e1 := pointShaded_eq_xor (hj := hj) (s := s) hD _ h1 h2
  have e2 := pointShaded_eq_xor (hj := hj) (s := s) hD _ h3 h4
  have hc : ∀ g q, (D.framePoint j v g q).1 = v.1 := fun g q => by
    obtain ⟨c, b⟩ := v
    cases b <;> cases h : D.isPositive c <;> simp [framePoint, h]
  rw [hc] at e1 e2
  have hP : ∀ g q, D.framePoint j v g q =
      (v.1, (D.framePoint j v g q).2.1, (D.framePoint j v g q).2.2) :=
    fun g q => Prod.ext (hc g q) rfl
  rw [← hP] at e1 e2
  rw [e1, e2, Bool.xor_assoc]
  congr 1
  obtain ⟨c, b⟩ := v
  have key : ∀ a b c : ℕ, (a + b + c) % 2 = 0 →
      decide (Odd a) = xor (decide (Odd b)) (decide (Odd c)) := fun a b c h => by
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      simp [Nat.odd_iff, hb, hc] <;> omega
  refine key _ _ _ ?_
  cases b <;> cases h : D.isPositive c <;>
    simp [framePoint, h, crossedCopies] at hg hq ⊢ <;> omega

variable (hD : D.IsPlanar) (hi : 3 ≤ j i) {G : Fin D.numCrossings × ℕ × ℕ → ZMod 3}
  (hsupp : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
    pointShaded hj s (c, X, Y) = false → G (c, X, Y) = 0)

include hD hi hsupp in
/-- The pairing with a shaded middle point by the jumps at its two sides. -/
theorem cellForm_single_middle {v : Fin D.numCrossings × Bool} (hv : D.componentAt v = i) {q : ℕ}
    (hq : q ≤ D.crossedCopies j v) (hP : pointShaded hj s (D.framePoint j v 1 q) = true) :
    cellForm hj s G (Pi.single (D.framePoint j v 1 q) 1) = passSign v *
      ((if q < D.crossedCopies j v then bandJump j G v (q + 1) else 0) -
        if 0 < q then bandJump j G v (q - 1) else 0) := by
  obtain ⟨c, b⟩ := v
  cases b
  · have hA : D.strandCopies j (c, false) = j i := strandCopies_eq_apply hv
    change cellForm hj s G (Pi.single (c, 1, q) 1) = _
    change q ≤ D.strandCopies j (c, true) at hq
    change pointShaded hj s (c, 1, q) = true at hP
    have hx := fun X Y (hX : X ≤ D.strandCopies j (c, false))
      (hY : Y ≤ D.strandCopies j (c, true)) => pointShaded_eq_xor (hj := hj) (s := s) hD c hX hY
    rw [hx 1 q (by omega) hq] at hP
    have hflip : ∀ X Y, X ≤ 2 → Y ≤ D.strandCopies j (c, true) →
        pointShaded hj s (c, X, Y) = decide ((X + Y) % 2 = (1 + q) % 2) := fun X Y hX hY => by
      rw [hx X Y (by omega) hY]
      cases h0 : pointShaded hj s (c, 0, 0) <;> simp [h0, Nat.odd_iff] at hP ⊢ <;>
        rcases Nat.mod_two_eq_zero_or_one (X + Y) with e | e <;> simp [e] <;> omega
    have z0 : G (c, 0, q) = 0 := hsupp c 0 q (by omega) hq
      (by rw [hflip 0 q (by omega) hq]; simp; omega)
    have z2 : G (c, 2, q) = 0 := hsupp c 2 q (by omega) hq
      (by rw [hflip 2 q le_rfl hq]; simp; omega)
    rw [cellForm_single]
    simp only [passSign, bandJump, framePoint, crossedCopies, Bool.not_false, Bool.false_eq_true,
      if_false, one_mul, cellDiff, hA]
    by_cases h1 : q < D.strandCopies j (c, true) <;> by_cases h2 : 0 < q
    all_goals simp [h1, h2, hq, show 1 < j i by omega, show 1 ≤ j i by omega]
    all_goals simp only [cellSign]
    · rw [hflip 1 q (by omega) hq, hflip 0 q (by omega) hq, hflip 0 (q - 1) (by omega) (by omega),
        hflip 1 (q - 1) (by omega) (by omega), Nat.sub_add_cancel h2]
      simp [show ¬ q % 2 = (1 + q) % 2 by omega, show (q - 1) % 2 = (1 + q) % 2 by omega,
        show ¬ (1 + (q - 1)) % 2 = (1 + q) % 2 by omega]
      linear_combination (0 : ZMod 3) * z0 + 0 * z2
    · rw [hflip 1 q (by omega) hq, hflip 0 q (by omega) hq]
      simp [show ¬ q % 2 = (1 + q) % 2 by omega]
      linear_combination z2 - z0
    · rw [hflip 0 (q - 1) (by omega) (by omega), hflip 1 (q - 1) (by omega) (by omega),
        Nat.sub_add_cancel h2]
      simp [show (q - 1) % 2 = (1 + q) % 2 by omega,
        show ¬ (1 + (q - 1)) % 2 = (1 + q) % 2 by omega]
      linear_combination z0 - z2
  · have hB : D.strandCopies j (c, true) = j i := strandCopies_eq_apply hv
    change q ≤ D.strandCopies j (c, false) at hq
    obtain ⟨X, Y, hXq, hYq, hXd, hX⟩ : ∃ X Y, D.framePoint j (c, true) 1 q = (c, X, Y) ∧
        Y = upperLevel j c 1 ∧
        X = (if D.isPositive c then q else D.strandCopies j (c, false) - q) ∧
        X ≤ D.strandCopies j (c, false) := by
      refine ⟨if D.isPositive c then q else D.strandCopies j (c, false) - q, upperLevel j c 1, ?_,
        rfl, rfl, by split_ifs <;> omega⟩
      cases h : D.isPositive c <;> simp [framePoint, upperLevel, crossedCopies, h]
    rw [hXq] at hP ⊢
    have hY0 : 0 < Y ∧ Y < D.strandCopies j (c, true) := by
      rw [hYq, upperLevel]; split_ifs <;> omega
    have hx := fun X Y (hX : X ≤ D.strandCopies j (c, false))
      (hY : Y ≤ D.strandCopies j (c, true)) => pointShaded_eq_xor (hj := hj) (s := s) hD c hX hY
    rw [hx X Y hX hY0.2.le] at hP
    have hflip : ∀ X' Y', X' ≤ D.strandCopies j (c, false) → Y' ≤ D.strandCopies j (c, true) →
        pointShaded hj s (c, X', Y') = decide ((X' + Y') % 2 = (X + Y) % 2) :=
        fun X' Y' hX' hY' => by
      rw [hx X' Y' hX' hY']
      cases h0 : pointShaded hj s (c, 0, 0) <;> simp [h0, Nat.odd_iff] at hP ⊢ <;>
        rcases Nat.mod_two_eq_zero_or_one (X' + Y') with e | e <;> simp [e] <;> omega
    have zl : G (c, X, Y - 1) = 0 := hsupp c X _ hX (by omega)
      (by rw [hflip X _ hX (by omega)]; simp; omega)
    have zh : G (c, X, Y + 1) = 0 := hsupp c X _ hX (by omega)
      (by rw [hflip X _ hX (by omega)]; simp; omega)
    set U : ℕ → ZMod 3 := fun X' => G (c, X', Y - 1) - G (c, X', Y + 1) with hU
    have hform : cellForm hj s G (Pi.single (c, X, Y) 1) =
        (if X < D.strandCopies j (c, false) then U (X + 1) else 0) -
          if 0 < X then U (X - 1) else 0 := by
      rw [cellForm_single]
      simp only [U, cellDiff]
      by_cases h1 : X < D.strandCopies j (c, false) <;> by_cases h2 : 0 < X
      all_goals simp [h1, h2, hX, hY0.1, hY0.2, hY0.2.le]
      all_goals simp only [cellSign]
      · rw [hflip X Y hX (by omega), hflip (X - 1) Y (by omega) (by omega),
          hflip (X - 1) (Y - 1) (by omega) (by omega), hflip X (Y - 1) hX (by omega),
          Nat.sub_add_cancel h2, Nat.sub_add_cancel hY0.1]
        simp [show ¬ (X - 1 + Y) % 2 = (X + Y) % 2 by omega,
          show (X - 1 + (Y - 1)) % 2 = (X + Y) % 2 by omega,
          show ¬ (X + (Y - 1)) % 2 = (X + Y) % 2 by omega]
        linear_combination (0 : ZMod 3) * zl + 0 * zh
      · rw [hflip X Y hX (by omega), hflip X (Y - 1) hX (by omega), Nat.sub_add_cancel hY0.1]
        simp [show ¬ (X + (Y - 1)) % 2 = (X + Y) % 2 by omega]
        linear_combination zl - zh
      · rw [hflip (X - 1) Y (by omega) (by omega), hflip (X - 1) (Y - 1) (by omega) (by omega),
          Nat.sub_add_cancel h2, Nat.sub_add_cancel hY0.1]
        simp [show ¬ (X - 1 + Y) % 2 = (X + Y) % 2 by omega,
          show (X - 1 + (Y - 1)) % 2 = (X + Y) % 2 by omega]
        linear_combination zh - zl
    rw [hform]
    simp only [passSign, bandJump, framePoint, crossedCopies, Bool.not_true, if_true, U]
    cases h : D.isPositive c <;> simp [upperLevel, h, hB] at hYq hXd ⊢ <;> subst hYq hXd
    · by_cases h1 : q < D.strandCopies j (c, false) <;> by_cases h2 : 0 < q
      · rw [if_pos (by omega), if_pos (by omega), if_pos h2, if_pos h1,
          show D.strandCopies j (c, false) - q + 1 = D.strandCopies j (c, false) - (q - 1) by omega,
          show D.strandCopies j (c, false) - q - 1 = D.strandCopies j (c, false) - (q + 1) by omega]
      · rw [if_neg (by omega), if_pos (by omega), if_neg h2, if_pos h1,
          show D.strandCopies j (c, false) - q - 1 = D.strandCopies j (c, false) - (q + 1) by omega]
      · rw [if_pos (by omega), if_neg (by omega), if_pos h2, if_neg h1,
          show D.strandCopies j (c, false) - q + 1 = D.strandCopies j (c, false) - (q - 1) by omega]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h2, if_neg h1]
    · rw [show j i - 1 + 1 = j i by omega, show j i - 1 - 1 = j i - 2 by omega]
      split_ifs <;> ring

variable {lam : Fin D.numCrossings → ZMod 3} (hlam : ∀ c ∉ selfCrossings i, lam c = 0)

include hD hi hsupp hlam in
/-- With multipliers, the same by the corrected jumps. -/
theorem cellForm_single_middle_sub {v : Fin D.numCrossings × Bool} (hv : D.componentAt v = i)
    {q : ℕ} (hq : q ≤ D.crossedCopies j v)
    (hP : pointShaded hj s (D.framePoint j v 1 q) = true) :
    cellForm hj s G (Pi.single (D.framePoint j v 1 q) 1) -
        ∑ c, lam c * armJump j (Pi.single (D.framePoint j v 1 q) 1) c = passSign v *
      ((if q < D.crossedCopies j v then correctedJump j i lam G v (q + 1) else 0) -
        if 0 < q then correctedJump j i lam G v (q - 1) else 0) := by
  rw [cellForm_single_middle hD hi hsupp hv hq hP]
  obtain ⟨c, b⟩ := v
  have hlevel : ∀ d, D.componentAt (d, true) = i →
      0 < upperLevel j d 1 ∧ upperLevel j d 1 < D.strandCopies j (d, true) := fun d hd => by
    have := strandCopies_eq_apply (j := j) hd
    rw [upperLevel]; split_ifs <;> omega
  cases b
  · have e : ∀ d, armJump j (Pi.single (D.framePoint j (c, false) 1 q) 1) d =
        if d = c then (if upperLevel j c 1 - 1 = q then 1 else 0) -
          (if upperLevel j c 1 + 1 = q then 1 else 0) else 0 := fun d => by
      by_cases hd : d = c
      · subst hd; simp [armJump, framePoint, Pi.single_apply]
      · simp [armJump, framePoint, hd]
    simp only [e, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, correctedJump, true_and]
    by_cases hc : c ∈ selfCrossings i
    · obtain ⟨h1, h2⟩ := hlevel c (by simpa [selfCrossings] using (mem_filter.1 hc).2.2)
      change q ≤ D.strandCopies j (c, true) at hq
      simp only [hc, true_and, passSign, Bool.false_eq_true, if_false, one_mul,
        show D.crossedCopies j (c, false) = D.strandCopies j (c, true) from rfl]
      by_cases e1 : upperLevel j c 1 - 1 = q
      · rw [if_pos e1, if_neg (show ¬ upperLevel j c 1 + 1 = q by omega),
          if_pos (show q < D.strandCopies j (c, true) by omega),
          if_pos (show q < D.strandCopies j (c, true) by omega),
          if_pos (show q + 1 = upperLevel j c 1 by omega)]
        split_ifs with h3 h4 <;> first | omega | ring
      · by_cases e2 : upperLevel j c 1 + 1 = q
        · rw [if_neg e1, if_pos e2, if_pos (show 0 < q by omega), if_pos (show 0 < q by omega),
            if_pos (show q - 1 = upperLevel j c 1 by omega)]
          split_ifs with h3 h4 <;> first | omega | ring
        · rw [if_neg e1, if_neg e2]
          split_ifs with h3 h4 h5 h6 <;> first | omega | ring
    · simp [hlam c hc, hc]
  · have e : ∀ d, armJump j (Pi.single (D.framePoint j (c, true) 1 q) 1) d = 0 := fun d => by
      have hne : ∀ Z : ℕ, Z ≠ upperLevel j c 1 →
          (Pi.single (D.framePoint j (c, true) 1 q) (1 : ZMod 3) :
            Fin D.numCrossings × ℕ × ℕ → ZMod 3) (c, 1, Z) = 0 := fun Z hZ => by
        rw [Pi.single_apply, if_neg]
        cases h : D.isPositive c <;> simp [framePoint, upperLevel, h] at hZ ⊢ <;> intro _ <;>
          omega
      by_cases hd : d = c
      · subst hd
        obtain ⟨h1, h2⟩ := hlevel d hv
        simp [armJump, hne (upperLevel j d 1 - 1) (by omega),
          hne (upperLevel j d 1 + 1) (by omega)]
      · have hne' : ∀ Z : ℕ, (D.framePoint j (c, true) 1 q) ≠ (d, 1, Z) := fun Z h => hd <| by
          have := congrArg Prod.fst h
          cases hp : D.isPositive c <;> simp [framePoint, hp] at this <;> exact this.symm
        simp [armJump, fun Z => (hne' Z).symm]
    simp [e, correctedJump]

variable (hglue : D.IsGlued j G)
  (hperp : ∀ φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3,
    cellForm hj s G (middleValue hj s i φ) =
      ∑ c, lam c * armJump j (middleValue hj s i φ) c)

include hi in
/-- A middle value sees the arms as any function does. -/
theorem armJump_congr {H H' : Fin D.numCrossings × ℕ × ℕ → ZMod 3}
    (h : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
      H (c, X, Y) = H' (c, X, Y)) {c : Fin D.numCrossings} (hc : c ∈ selfCrossings i) :
    armJump j H c = armJump j H' c := by
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
  have hA := strandCopies_eq_apply (j := j) h1
  have hB := strandCopies_eq_apply (j := j) h2
  have hY : 0 < upperLevel j c 1 ∧ upperLevel j c 1 < D.strandCopies j (c, true) := by
    rw [upperLevel]; split_ifs <;> omega
  simp only [armJump, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h c 1 _ (by omega) (by omega), h c 1 _ (by omega) (by omega)]

include hD hi hsupp hlam hperp in
/-- The equation of a shaded middle region. -/
theorem sum_passSign_mul_correctedJump_eq_zero {v : Fin D.numCrossings × Bool}
    (hv : D.componentAt v = i) {q : ℕ} (hq : q ≤ D.crossedCopies j v)
    (hP : pointShaded hj s (D.framePoint j v 1 q) = true) :
    (0 < q → q < D.crossedCopies j v →
      correctedJump j i lam G v (q + 1) = correctedJump j i lam G v (q - 1)) ∧
    (q = D.crossedCopies j v →
      correctedJump j i lam G (D.nextVisit v) 1 = passSign v * passSign (D.nextVisit v) *
        correctedJump j i lam G v (q - 1)) := by
  classical
  have hS : 1 < D.strandCopies j v := by rw [strandCopies_eq_apply hv]; omega
  obtain ⟨hle1, hle2⟩ := framePoint_le v hS.le hq
  have hmid : D.regionLabel j (D.framePoint j v 1 q) ∈ shadedMiddle hj s i ↔
      IsMiddle j i (D.framePoint j v 1 q) := by
    rw [shadedMiddle, mem_filter, ← regionLabel_mem_middleRegions_iff hi _ hle2]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := regionPoint_mem hi h
    exact (pointShaded_eq_of_regionLabel_eq hD h1 h2 hle1 hle2 (h3 hj)).trans hP
  have key : ∀ R (hR : R ∈ shadedMiddle hj s i) (S : Finset (Fin D.numCrossings × ℕ × ℕ)),
      (∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
        (D.regionLabel j (c, X, Y) = R ↔ (c, X, Y) ∈ S)) →
      ∑ P ∈ S,
        (cellForm hj s G (Pi.single P 1) - ∑ c, lam c * armJump j (Pi.single P 1) c) = 0 := by
    intro R hR S hS
    have hcongr : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
        middleValue hj s i (Pi.single ⟨R, hR⟩ (1 : ZMod 3)) (c, X, Y) =
          (∑ P ∈ S, Pi.single P (1 : ZMod 3) : Fin D.numCrossings × ℕ × ℕ → ZMod 3) (c, X, Y) := by
      intro c X Y hX hY
      rw [middleValue_apply, Finset.sum_apply, Finset.sum_pi_single]
      by_cases h : D.regionLabel j (c, X, Y) = R
      · rw [dif_pos (by rw [h]; exact hR), if_pos ((hS c X Y hX hY).1 h)]
        simp [h]
      · rw [if_neg fun h' => h ((hS c X Y hX hY).2 h')]
        split_ifs with h' <;> simp [h]
    have h := hperp (Pi.single ⟨R, hR⟩ 1)
    rw [cellForm_congr hcongr, map_sum] at h
    rw [sum_sub_distrib, h, sub_eq_zero]
    refine Eq.trans ?_ sum_comm
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum]
    by_cases hc : c ∈ selfCrossings i
    · rw [armJump_congr hi hcongr hc, map_sum, Finset.sum_apply]
    · simp [hlam c hc]
  refine ⟨fun h0 h1 => ?_, fun hC => ?_⟩
  · obtain ⟨hx1, hx2, hm⟩ : (0 < (D.framePoint j v 1 q).2.1 ∧ (D.framePoint j v 1 q).2.1 <
          D.strandCopies j ((D.framePoint j v 1 q).1, false)) ∧
        (0 < (D.framePoint j v 1 q).2.2 ∧ (D.framePoint j v 1 q).2.2 <
          D.strandCopies j ((D.framePoint j v 1 q).1, true)) ∧
        IsMiddle j i (D.framePoint j v 1 q) := by
      obtain ⟨c, b⟩ := v
      cases b
      · exact ⟨⟨one_pos, hS⟩, ⟨h0, h1⟩, Or.inl ⟨hv, rfl⟩⟩
      · cases h : D.isPositive c <;>
          simp [framePoint, IsMiddle, upperLevel, crossedCopies, h, hv] at h1 hS ⊢ <;> omega
    have hlab : D.regionLabel j (D.framePoint j v 1 q) = .inl (D.framePoint j v 1 q) := by
      generalize D.framePoint j v 1 q = P at hx1 hx2
      simp [regionLabel, hx1.1, hx1.2, hx2.1.ne', hx2.2.ne]
    have hR := hmid.2 hm
    rw [hlab] at hR
    have e := key _ hR {D.framePoint j v 1 q} fun c X Y _ _ => by
      rw [mem_singleton]
      refine ⟨fun h => eq_of_regionLabel_eq_square h, fun h => by rw [h, hlab]⟩
    rw [sum_singleton, cellForm_single_middle_sub hD hi hsupp hlam hv hq hP, if_pos h1,
      if_pos h0] at e
    have h := congrArg (passSign v * ·) e
    simp only [← mul_assoc, passSign_mul_self, one_mul, mul_zero] at h
    exact sub_eq_zero.1 h
  · subst hC
    have hv' : D.componentAt (D.nextVisit v) = i := (D.componentAt_nextVisit v).trans hv
    have hS' := hS.trans_eq (strandCopies_nextVisit v).symm
    have hlab : D.regionLabel j (D.framePoint j v 1 (D.crossedCopies j v)) =
        .inr (.inl (v, 1)) := by
      rw [(regionLabel_framePoint hj v hS.le).2, if_neg one_ne_zero, if_neg hS.ne]
    have hlab' : D.regionLabel j (D.framePoint j (D.nextVisit v) 1 0) = .inr (.inl (v, 1)) := by
      rw [(regionLabel_framePoint hj _ hS'.le).1, if_neg one_ne_zero, if_neg hS'.ne,
        Equiv.symm_apply_apply]
    have hR := hmid.2 ((isMiddle_framePoint hi v hS.le (Or.inr rfl)).2 ⟨hv, rfl⟩)
    rw [hlab] at hR
    have hne : D.framePoint j v 1 (D.crossedCopies j v) ≠
        D.framePoint j (D.nextVisit v) 1 0 := by
      generalize D.nextVisit v = w at hv' hS'
      obtain ⟨c, b⟩ := v
      obtain ⟨d, b'⟩ := w
      intro h
      obtain rfl : c = d := by
        have := congrArg Prod.fst h
        cases b <;> cases b' <;> cases hp : D.isPositive c <;> cases hp' : D.isPositive d <;>
          simpa [framePoint, hp, hp'] using this
      have hA := crossedCopies_pos hj (c, true)
      have hB := crossedCopies_pos hj (c, false)
      cases b <;> cases b' <;> cases hp : D.isPositive c <;>
        simp [framePoint, crossedCopies, hp] at h hA hB hS hS' <;> omega
    have hP' : pointShaded hj s (D.framePoint j (D.nextVisit v) 1 0) = true := by
      rw [← isGlued_pointShaded (hj := hj) (s := s) hD v 1 hS.le, hP]
    have e := key _ hR {D.framePoint j v 1 (D.crossedCopies j v),
        D.framePoint j (D.nextVisit v) 1 0} fun c X Y hX hY => by
      rw [mem_insert, mem_singleton]
      refine ⟨fun h => eq_of_regionLabel_eq_band c hX hY h, ?_⟩
      rintro (h | h) <;> rw [h] <;> assumption
    rw [sum_pair hne, cellForm_single_middle_sub hD hi hsupp hlam hv le_rfl hP,
      cellForm_single_middle_sub hD hi hsupp hlam hv' (Nat.zero_le _) hP', if_neg (lt_irrefl _),
      if_pos (crossedCopies_pos hj v), if_pos (crossedCopies_pos hj _), if_neg (lt_irrefl _)] at e
    have h1 := passSign_mul_self (D := D) (D.nextVisit v)
    linear_combination passSign (D.nextVisit v) * e -
      correctedJump j i lam G (D.nextVisit v) 1 * h1

include hD hi hsupp hlam hglue hperp in
/-- When the band passes under an odd number of parallels in all, the corrected jumps vanish at
the unshaded middle points. -/
theorem correctedJump_eq_zero
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    {v : Fin D.numCrossings × Bool} (hv : D.componentAt v = i) {q : ℕ}
    (hq : q ≤ D.crossedCopies j v) (hP : pointShaded hj s (D.framePoint j v 1 q) = false) :
    correctedJump j i lam G v q = 0 := by
  classical
  set st : Fin D.numCrossings × Bool → Bool :=
    fun v => pointShaded hj s (D.framePoint j v 1 0)
  set en : Fin D.numCrossings × Bool → Bool :=
    fun v => pointShaded hj s (D.framePoint j v 1 (D.crossedCopies j v))
  set x : Fin D.numCrossings × Bool → ZMod 3 :=
    fun v => if st v then correctedJump j i lam G v 1 else correctedJump j i lam G v 0
  have hS : ∀ {w}, D.componentAt w = i → 2 ≤ D.strandCopies j w := fun h => by
    rw [strandCopies_eq_apply h]; omega
  have halt : ∀ {w}, D.componentAt w = i → ∀ q, q ≤ D.crossedCopies j w →
      pointShaded hj s (D.framePoint j w 1 q) = xor (st w) (decide (Odd q)) := fun {w} hw q hq => by
    have h1 := hS hw
    simp only [st]
    rw [pointShaded_framePoint (g := 1) (q := q) hD w (by omega) hq,
      pointShaded_framePoint (g := 1) (q := 0) hD w (by omega) (Nat.zero_le _), Bool.xor_assoc]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one q with e | e <;> simp [Nat.odd_iff, e] <;> omega
  -- along a visit
  have hall : ∀ {w}, D.componentAt w = i → ∀ q, q ≤ D.crossedCopies j w →
      pointShaded hj s (D.framePoint j w 1 q) = false → correctedJump j i lam G w q = x w := by
    intro w hw q
    induction q using Nat.twoStepInduction with
    | zero => intro _ h; rw [halt hw 0 (Nat.zero_le _)] at h; simp at h; simp [x, h]
    | one => intro hq h; rw [halt hw 1 hq] at h; simp at h; simp [x, h]
    | more q ih1 _ =>
      intro hq h
      rw [halt hw _ hq] at h
      have hblack : pointShaded hj s (D.framePoint j w 1 (q + 1)) = true := by
        rw [halt hw _ (by omega)]
        rcases Nat.mod_two_eq_zero_or_one q with e | e <;>
          simp [Nat.odd_iff, show (q + 2) % 2 = q % 2 by omega, e] at h ⊢ <;>
          simp [h, show (q + 1) % 2 = 1 - q % 2 by omega, e]
      have := (sum_passSign_mul_correctedJump_eq_zero hD hi hsupp hlam hperp hw
        (q := q + 1) (by omega) hblack).1 (Nat.succ_pos _) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [this]
      refine ih1 (by omega) ?_
      rw [halt hw _ (by omega)]
      rwa [show decide (Odd q) = decide (Odd (q + 2)) by
        rw [decide_eq_decide, Nat.odd_iff, Nat.odd_iff]; omega]
  -- from visit to visit
  let c : Fin D.numCrossings × Bool → ZMod 3 := fun v =>
    if en v then passSign v * passSign (D.nextVisit v) else 1
  have hglued : ∀ {w}, D.componentAt w = i → st (D.nextVisit w) = en w := fun {w} hw =>
    (isGlued_pointShaded (hj := hj) (s := s) hD w 1 (by have := hS hw; omega)).symm
  have hstep : ∀ {w}, D.componentAt w = i → x (D.nextVisit w) = c w * x w := fun {w} hw => by
    have hw' : D.componentAt (D.nextVisit w) = i := (D.componentAt_nextVisit w).trans hw
    have hC := crossedCopies_pos hj w
    cases he : en w
    · have hs' : st (D.nextVisit w) = false := (hglued hw).trans he
      simp only [c, he, Bool.false_eq_true, if_false, one_mul]
      rw [← hall hw' 0 (Nat.zero_le _) hs', ← hall hw _ le_rfl he]
      have hcorr : ∀ (u : Fin D.numCrossings × Bool) q, D.componentAt u = i →
          (q = 0 ∨ q = D.crossedCopies j u) → correctedJump j i lam G u q = bandJump j G u q := by
        intro u q hu hq
        rw [correctedJump, if_neg, sub_zero]
        rintro ⟨hb, hself, hq'⟩
        obtain ⟨d, b⟩ := u
        obtain rfl : b = false := hb
        have : D.strandCopies j (d, true) = j i :=
          strandCopies_eq_apply (mem_filter.1 hself).2.2
        rcases hq with rfl | rfl <;> simp [upperLevel, crossedCopies] at hq' <;>
          split_ifs at hq' <;> omega
      rw [hcorr _ _ hw' (Or.inl rfl), hcorr _ _ hw (Or.inr rfl), bandJump, bandJump,
        hglue w 0 (Nat.zero_le _), hglue w 2 (hS hw)]
    · have hs' : st (D.nextVisit w) = true := (hglued hw).trans he
      simp only [c, he, if_true]
      rw [show x (D.nextVisit w) = correctedJump j i lam G (D.nextVisit w) 1 by simp [x, hs'],
        (sum_passSign_mul_correctedJump_eq_zero hD hi hsupp hlam hperp hw le_rfl he).2 rfl]
      congr 1
      refine hall hw _ (Nat.sub_le _ _) ?_
      rw [halt hw _ (Nat.sub_le _ _)]
      have := halt hw _ le_rfl
      rw [show pointShaded hj s _ = en w from rfl, he] at this
      rcases Nat.mod_two_eq_zero_or_one (D.crossedCopies j w) with e | e <;>
        cases hh : st w <;> simp [hh, Nat.odd_iff, e] at this ⊢ <;> omega
  -- the product of the changes of sign
  let T := {v : Fin D.numCrossings × Bool // D.componentAt v = i}
  let σ : Equiv.Perm T := D.nextVisit.subtypePerm fun v => by rw [componentAt_nextVisit]
  have hzero : ∃ w : T, x w.1 = 0 := by
    by_contra hne
    have hne' : ∏ w : T, x w.1 ≠ 0 := prod_ne_zero_iff.2 fun w _ h => hne ⟨w, h⟩
    have h1 : ∏ w : T, c w.1 = 1 := by
      refine (mul_eq_right₀ hne').1 ?_
      rw [← prod_mul_distrib, prod_congr rfl fun w _ => (hstep w.2).symm]
      exact σ.prod_comp univ (fun w : T => x w.1) (by simp)
    have hτ : ∀ w : T, c w.1 = (if en w.1 then passSign w.1 else 1) *
        (if st (σ w).1 then passSign (σ w).1 else 1) := fun w => by
      show (if en w.1 then _ else _) =
        _ * (if st (D.nextVisit w.1) then passSign (D.nextVisit w.1) else 1)
      rw [hglued w.2]
      cases en w.1 <;> simp
    rw [prod_congr rfl fun w _ => hτ w, prod_mul_distrib,
      Equiv.prod_comp σ fun w : T => if st w.1 then passSign w.1 else 1, ← prod_mul_distrib] at h1
    have hflip : ∀ w : T, (if en w.1 then (-1 : ZMod 3) else 1) * (if st w.1 then -1 else 1) =
        (-1) ^ D.crossedCopies j w.1 := fun w => by
      have := halt w.2 _ le_rfl
      rw [show pointShaded hj s _ = en w.1 from rfl] at this
      rw [this]
      rcases Nat.even_or_odd (D.crossedCopies j w.1) with e | e <;>
        cases st w.1 <;> simp [e.neg_one_pow, e, Nat.not_odd_iff_even.2]
    have hsq : ∏ w : T, (-1 : ZMod 3) ^ D.crossedCopies j w.1 = 1 := by
      rw [prod_congr rfl fun w _ => (hflip w).symm, prod_mul_distrib,
        ← Equiv.prod_comp σ fun w : T => if st w.1 then (-1 : ZMod 3) else 1, ← prod_mul_distrib]
      refine prod_eq_one fun w _ => ?_
      show _ * (if st (D.nextVisit w.1) then _ else _) = _
      rw [hglued w.2]
      cases en w.1 <;> simp
    have hlow : ∏ w : T, (if w.1.2 then 1 else (-1 : ZMod 3) ^ D.crossedCopies j w.1) = -1 := by
      rw [← prod_subtype (univ.filter fun v => D.componentAt v = i) (fun v => by simp)
        fun v => if v.2 then (1 : ZMod 3) else (-1) ^ D.crossedCopies j v, prod_filter,
        Fintype.prod_prod_type]
      simp only [Fintype.prod_bool, Bool.false_eq_true, if_false, if_true, ite_self, one_mul]
      rw [show (∏ d, if D.componentAt (d, false) = i then
          (-1 : ZMod 3) ^ D.crossedCopies j (d, false) else 1) = ∏ d,
          (-1 : ZMod 3) ^ (if D.componentAt (d, false) = i then j (D.componentAt (d, true)) else 0)
        from prod_congr rfl fun d _ => by split_ifs <;> simp [crossedCopies, strandCopies],
        prod_pow_eq_pow_sum, hodd.neg_one_pow]
    have hmul : ∀ w : T, (if en w.1 then passSign w.1 else 1) *
        (if st w.1 then passSign w.1 else 1) *
        (if w.1.2 then 1 else (-1 : ZMod 3) ^ D.crossedCopies j w.1) =
          (-1) ^ D.crossedCopies j w.1 := fun w => by
      have := hflip w
      unfold passSign
      cases hb : w.1.2 <;>
        simp only [Bool.false_eq_true, if_false, if_true, mul_one, ite_self, one_mul]
      exact this
    have h2 :=
      congrArg (· * ∏ w : T, (if w.1.2 then 1 else (-1 : ZMod 3) ^ D.crossedCopies j w.1)) h1
    simp only [← prod_mul_distrib, prod_congr rfl fun w _ => hmul w, one_mul] at h2
    rw [hsq, hlow] at h2
    exact absurd h2 (by decide)
  obtain ⟨⟨w, hw⟩, hxw⟩ := hzero
  have hit : ∀ n, x (D.nextVisit^[n] w) = 0 := fun n => by
    induction n with
    | zero => exact hxw
    | succ n ih =>
      rw [Function.iterate_succ_apply',
        hstep ((D.componentAt_iterate_nextVisit n w).trans hw), ih, mul_zero]
  obtain ⟨n, rfl⟩ := D.exists_iterate_nextVisit (hw.trans hv.symm)
  rw [hall hv q hq hP, hit]

include hD hi hsupp hlam hglue hperp in
/-- Such a function has no jump across the band. -/
theorem isBandConstant_of_perp
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    IsBandConstant j i G := by
  intro c
  refine ⟨fun hc Y hY hne => ?_, fun hc X hX => ?_⟩
  · have hA := strandCopies_eq_apply (j := j) hc
    change Y ≤ D.crossedCopies j (c, false) at hY
    cases hs : pointShaded hj s (D.framePoint j (c, false) 1 Y)
    · have h := correctedJump_eq_zero hD hi hsupp hlam hglue hperp hodd hc hY hs
      rw [correctedJump, if_neg (fun h' => hne (mem_filter.1 h'.2.1).2.2 h'.2.2), sub_zero] at h
      simpa [bandJump, framePoint, sub_eq_zero] using h
    · have hz : ∀ g ≤ 2, g ≠ 1 → G (c, g, Y) = 0 := fun g hg hg1 => by
        refine hsupp c g Y (by omega) hY ?_
        have h1 := pointShaded_framePoint (hj := hj) (s := s) hD (c, false) (g := 1) (by omega) hY
        have h2 := pointShaded_framePoint (hj := hj) (s := s) hD (c, false) (g := g) (by omega) hY
        rw [hs] at h1
        change pointShaded hj s (c, g, Y) = _ at h2
        rw [h2]
        rcases Nat.mod_two_eq_zero_or_one Y with e | e <;>
          cases hb : pointShaded hj s (D.framePoint j (c, false) 0 0) <;>
          simp [hb, Nat.odd_iff] at h1 ⊢ <;> omega
      rw [hz 0 (by omega) (by omega), hz 2 le_rfl (by omega)]
  · have hB := strandCopies_eq_apply (j := j) hc
    set q := if D.isPositive c then X else D.strandCopies j (c, false) - X with hq
    have hqC : q ≤ D.crossedCopies j (c, true) := by
      change q ≤ D.strandCopies j (c, false)
      rw [hq]; split_ifs <;> omega
    have hframe : ∀ g ≤ j i, D.framePoint j (c, true) g q = (c, X, upperLevel j c g) :=
      fun g hg => by
      cases h : D.isPositive c <;>
        simp [framePoint, upperLevel, crossedCopies, q, h, Nat.sub_sub_self hX]
    cases hs : pointShaded hj s (D.framePoint j (c, true) 1 q)
    · have h := correctedJump_eq_zero hD hi hsupp hlam hglue hperp hodd hc hqC hs
      rw [correctedJump, if_neg (fun h' => Bool.noConfusion h'.1), sub_zero, bandJump,
        hframe 0 (by omega), hframe 2 (by omega)] at h
      exact sub_eq_zero.1 h
    · have hz : ∀ g ≤ 2, g ≠ 1 → G (c, X, upperLevel j c g) = 0 := fun g hg hg1 => by
        rw [← hframe g (by omega)]
        obtain ⟨h3, h4⟩ := framePoint_le (j := j) (c, true) (g := g) (by omega) hqC
        have h1 := pointShaded_framePoint (hj := hj) (s := s) hD (c, true) (g := 1) (by omega) hqC
        have h2 := pointShaded_framePoint (hj := hj) (s := s) hD (c, true) (g := g) (by omega) hqC
        rw [hs] at h1
        rw [hframe g (by omega)] at h2 h3 h4 ⊢
        refine hsupp c _ _ h3 h4 ?_
        rw [h2]
        rcases Nat.mod_two_eq_zero_or_one q with e | e <;>
          cases hb : pointShaded hj s (D.framePoint j (c, true) 0 0) <;>
          simp [hb, Nat.odd_iff] at h1 ⊢ <;> omega
      rw [hz 0 (by omega) (by omega), hz 2 le_rfl (by omega)]

include hD hi hlam in
/-- The multipliers of the zero function vanish where the centre is unshaded. -/
theorem eq_zero_of_armJump_eq_zero
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (h : ∀ φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3,
      ∑ c, lam c * armJump j (middleValue hj s i φ) c = 0)
    {c : Fin D.numCrossings} (hc : c ∈ unshadedCentres hj s i) : lam c = 0 := by
  obtain ⟨hself, hcentre⟩ := mem_filter.1 hc
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hself
  have hA := strandCopies_eq_apply (j := j) h1
  have hB := strandCopies_eq_apply (j := j) h2
  have hY : upperLevel j c 1 ≤ D.crossedCopies j (c, false) := by
    change upperLevel j c 1 ≤ D.strandCopies j (c, true)
    rw [upperLevel]; split_ifs <;> omega
  have h0 := correctedJump_eq_zero (G := 0) hD hi (fun _ _ _ _ _ _ => rfl) hlam
    (fun _ _ _ => rfl) (fun φ => by rw [h φ, map_zero]; rfl) hodd h1 hY hcentre
  rw [correctedJump, if_pos ⟨rfl, hself, rfl⟩] at h0
  simpa [bandJump] using h0

end Canon.LinkDiagram

end
