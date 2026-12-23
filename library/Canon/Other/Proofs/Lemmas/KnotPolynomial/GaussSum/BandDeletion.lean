import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.BandPropagation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCable

/-!
# Deleting a band at the sixth root

When a component with at least three parallels passes under an odd number of parallels in all,
two of its parallels can be deleted without a change of the bracket at `exp (-5πi/12)`. The values
on the middle of the band split off an isotropic space from the Gauss sum at three of the straight
resolution, and what is orthogonal to it comes from the smaller cable.
-/

noncomputable section

open Finset Module

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {j : D.Component → ℕ} {i : D.Component}

section Constant

variable {hj : ∀ x, 0 < j x} {s : (D.cable j).Shading}

/-- Functions without jump across the band pair as on the smaller cable. -/
theorem cellForm_eq_bandLess (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {G H : Fin D.numCrossings × ℕ × ℕ → ZMod 3} (hG : IsBandConstant j i G)
    (hH : IsBandConstant j i H) :
    cellForm hj s G H = cellForm (bandLess_pos hj hi) (bandLessShading hj hD hi s)
      (fun P => G (liftPoint i P)) (fun P => H (liftPoint i P)) := by
  rw [cellForm_apply, cellForm_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_cells_eq_add hi (fun P => cellSign hj s P * cellDiff G P * cellDiff H P) c]
  have hband : sumBandCells j i (fun P => cellSign hj s P * cellDiff G P * cellDiff H P) c = 0 := by
    have hflip : ∀ X Y, X + 1 ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
        cellSign hj s (c, X + 1, Y) = -cellSign hj s (c, X, Y) := fun X Y hX hY => by
      simp only [cellSign, pointShaded_eq_xor hD c hX hY,
        pointShaded_eq_xor hD c (show X ≤ _ by omega) hY]
      rcases Nat.mod_two_eq_zero_or_one (X + Y) with e | e <;>
        cases pointShaded hj s (c, 0, 0) <;>
        simp [Nat.odd_iff, e, show (X + 1 + Y) % 2 = 1 - (X + Y) % 2 by omega]
    have hflip' : ∀ X Y, X ≤ D.strandCopies j (c, false) → Y + 1 ≤ D.strandCopies j (c, true) →
        cellSign hj s (c, X, Y + 1) = -cellSign hj s (c, X, Y) := fun X Y hX hY => by
      simp only [cellSign, pointShaded_eq_xor hD c hX hY,
        pointShaded_eq_xor hD c hX (show Y ≤ _ by omega)]
      rcases Nat.mod_two_eq_zero_or_one (X + Y) with e | e <;>
        cases pointShaded hj s (c, 0, 0) <;>
        simp [Nat.odd_iff, e, show (X + (Y + 1)) % 2 = 1 - (X + Y) % 2 by omega]
    unfold sumBandCells
    have hlow : ∀ hl : D.componentAt (c, false) = i,
      ∑ Y ∈ range (D.strandCopies (bandLess j i) (c, true)),
        (cellSign hj s (c, 0, (liftPoint i (c, 0, Y)).2.2) *
              cellDiff G (c, 0, (liftPoint i (c, 0, Y)).2.2) *
              cellDiff H (c, 0, (liftPoint i (c, 0, Y)).2.2) +
            cellSign hj s (c, 1, (liftPoint i (c, 0, Y)).2.2) *
              cellDiff G (c, 1, (liftPoint i (c, 0, Y)).2.2) *
              cellDiff H (c, 1, (liftPoint i (c, 0, Y)).2.2)) = 0 := fun hl => by
      have hA := strandCopies_eq_apply (j := j) hl
      refine sum_eq_zero fun Y hY => ?_
      rw [mem_range, strandCopies_bandLess] at hY
      set y := (liftPoint i (c, 0, Y)).2.2 with hy
      have hy1 : y + 1 ≤ D.strandCopies j (c, true) := by
        simp only [y, liftPoint]; split_ifs at hY ⊢ <;> simp_all <;> omega
      have hne : D.componentAt (c, true) = i → y ≠ upperLevel j c 1 ∧ y + 1 ≠ upperLevel j c 1 :=
        fun hu => by
          have hB := strandCopies_eq_apply (j := j) hu
          cases hp : D.isPositive c <;> simp [y, liftPoint, upperLevel, hu, hp] at hY ⊢
          all_goals omega
      have key : ∀ {K : Fin D.numCrossings × ℕ × ℕ → ZMod 3}, IsBandConstant j i K →
          cellDiff K (c, 1, y) = cellDiff K (c, 0, y) := fun {K} hK => by
        simp only [cellDiff, zero_add]
        linear_combination -((hK c).1 hl y (by omega) fun hu => (hne hu).1) +
          (hK c).1 hl (y + 1) hy1 fun hu => (hne hu).2
      rw [key hG, key hH, show cellSign hj s (c, 1, y) = -cellSign hj s (c, 0, y) from
        hflip 0 y (by omega) (by omega)]
      ring
    have hup : ∀ hu : D.componentAt (c, true) = i, ∑ X ∈ range (D.strandCopies j (c, false)),
        (cellSign hj s (c, X, min (upperLevel j c 0) (upperLevel j c 2)) *
              cellDiff G (c, X, min (upperLevel j c 0) (upperLevel j c 2)) *
              cellDiff H (c, X, min (upperLevel j c 0) (upperLevel j c 2)) +
            cellSign hj s (c, X, min (upperLevel j c 0) (upperLevel j c 2) + 1) *
              cellDiff G (c, X, min (upperLevel j c 0) (upperLevel j c 2) + 1) *
              cellDiff H (c, X, min (upperLevel j c 0) (upperLevel j c 2) + 1)) = 0 := fun hu => by
      have hB := strandCopies_eq_apply (j := j) hu
      refine sum_eq_zero fun X hX => ?_
      rw [mem_range] at hX
      set b := min (upperLevel j c 0) (upperLevel j c 2) with hb
      have key : ∀ {K : Fin D.numCrossings × ℕ × ℕ → ZMod 3}, IsBandConstant j i K →
          cellDiff K (c, X, b + 1) = -cellDiff K (c, X, b) := fun {K} hK => by
        have e1 := (hK c).2 hu X hX.le
        have e2 := (hK c).2 hu (X + 1) hX
        cases hp : D.isPositive c
        · simp [b, upperLevel, hp, cellDiff] at e1 e2 ⊢
          linear_combination e1 + e2
        · rw [show b = D.strandCopies j (c, true) - 2 by simp [b, upperLevel, hp]]
          simp only [upperLevel, hp, if_true, Nat.sub_zero] at e1 e2
          simp only [cellDiff]
          rw [show D.strandCopies j (c, true) - 2 + 1 + 1 = D.strandCopies j (c, true) by omega]
          linear_combination -e1 - e2
      have hb1 : b + 1 ≤ D.strandCopies j (c, true) := by
        simp only [b, upperLevel]; split_ifs <;> omega
      rw [key hG, key hH, hflip' X b hX.le hb1]
      ring
    split_ifs with h1 h2 h2 <;> simp [*]
  rw [hband, add_zero]
  refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
  rw [mem_range] at hX hY
  rw [cellDiff_comp_liftPoint, cellDiff_comp_liftPoint, cellSign, cellSign,
    pointShaded_bandLessShading hj hD hi s c hX.le hY.le]

/-- The product of the straight factors does not see the band. -/
theorem prod_straightFactor_bandLess (hD : D.IsPlanar) (hi : 3 ≤ j i) {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) :
    ∏ x, straightFactor a (s.shaded (x, 0)) =
      ∏ x, straightFactor a ((bandLessShading hj hD hi s).shaded (x, 0)) := by
  let f : Fin D.numCrossings × ℕ × ℕ → Additive ℂ :=
    fun P => Additive.ofMul (straightFactor a (pointShaded hj s P))
  let f' : Fin D.numCrossings × ℕ × ℕ → Additive ℂ := fun P => f (liftPoint i P)
  apply Additive.ofMul.injective
  rw [ofMul_prod, ofMul_prod, sum_congr rfl fun x _ => show Additive.ofMul (straightFactor a
      (s.shaded (x, 0))) = f (D.cornerPoint j (x, 0)) by
    simp only [f, ← shaded_eq_pointShaded hD],
    sum_cornerPoint f, sum_congr rfl fun x _ => show Additive.ofMul (straightFactor a
      ((bandLessShading hj hD hi s).shaded (x, 0))) =
        f' (D.cornerPoint (bandLess j i) (x, 0)) from rfl,
    sum_cornerPoint f']
  refine sum_congr rfl fun c _ => ?_
  rw [sum_cells_eq_add hi f c]
  refine (congrArg (_ + ·) ?_).trans (add_zero _)
  have key : ∀ P Q, pointShaded hj s Q = !pointShaded hj s P → f P + f Q = 0 := fun P Q h => by
    simp only [f, ← ofMul_mul, h, straightFactor_mul_not ha, ofMul_one]
  have h1 : ∀ hl : D.componentAt (c, false) = i, ∀ Y, Y ≤ D.strandCopies j (c, true) →
      f (c, 0, Y) + f (c, 1, Y) = 0 := fun hl Y hY => key _ _ <| by
    have hA := strandCopies_eq_apply (j := j) hl
    rw [pointShaded_eq_xor hD c (show 1 ≤ _ by omega) hY,
      pointShaded_eq_xor hD c (Nat.zero_le _) hY]
    rcases Nat.mod_two_eq_zero_or_one Y with e | e <;>
      cases pointShaded hj s (c, 0, 0) <;> simp [Nat.odd_iff, e, Nat.add_mod]
  have h2 : ∀ X Y, X ≤ D.strandCopies j (c, false) → Y + 1 ≤ D.strandCopies j (c, true) →
      f (c, X, Y) + f (c, X, Y + 1) = 0 := fun X Y hX hY => key _ _ <| by
    rw [pointShaded_eq_xor hD c hX hY, pointShaded_eq_xor hD c hX (show Y ≤ _ by omega)]
    rcases Nat.mod_two_eq_zero_or_one (X + Y) with e | e <;>
      cases pointShaded hj s (c, 0, 0) <;>
      simp [Nat.odd_iff, e, show (X + (Y + 1)) % 2 = 1 - (X + Y) % 2 by omega]
  unfold sumBandCells
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · split_ifs with hl
    · refine sum_eq_zero fun Y hY => h1 hl _ ?_
      rw [mem_range] at hY
      exact (liftPoint_le hi c (X := 0) (Nat.zero_le _) hY.le).2
    · rfl
  · split_ifs with hu
    · refine sum_eq_zero fun X hX => h2 X _ (mem_range.1 hX).le ?_
      have := strandCopies_eq_apply (j := j) hu
      simp only [upperLevel]; split_ifs <;> omega
    · rfl

/-- Middle values with no difference along the arms have no jump across the band. -/
theorem isBandConstant_middleValue (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3}
    (hφ : ∀ c ∈ unshadedCentres hj s i, armJump j (middleValue hj s i φ) c = 0) :
    IsBandConstant j i (middleValue hj s i φ) := by
  intro c
  have hl := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have hu := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  refine ⟨fun h Y hY hne => ?_, fun h X hX => ?_⟩
  · have := hl h
    rw [middleValue_eq_zero hD hi φ c (Nat.zero_le _) hY (Or.inl ?_),
      middleValue_eq_zero hD hi φ c (by omega) hY (Or.inl ?_)] <;>
    · rintro (⟨-, h'⟩ | ⟨h', h''⟩)
      · simp at h'
      · exact hne h' h''
  · have hB := hu h
    have hle : ∀ g ≤ 2, upperLevel j c g ≤ D.strandCopies j (c, true) := fun g hg => by
      rw [upperLevel]; split_ifs <;> omega
    have hne : ∀ g ≤ 2, g ≠ 1 → upperLevel j c g ≠ upperLevel j c 1 := fun g hg hg' => by
      simp only [upperLevel]; split_ifs <;> omega
    by_cases hX1 : D.componentAt (c, false) = i ∧ X = 1
    · obtain ⟨hl', rfl⟩ := hX1
      have hA := hl hl'
      have hself : c ∈ selfCrossings i := mem_filter.2 ⟨mem_univ _, hl', h⟩
      cases hc : pointShaded hj s (bandCentre j c)
      · have h0 := hφ c (mem_filter.2 ⟨hself, hc⟩)
        cases hp : D.isPositive c
        · simpa [armJump, upperLevel, hp, sub_eq_zero] using h0
        · simp only [armJump, upperLevel, hp, if_true, LinearMap.coe_mk, AddHom.coe_mk,
            show D.strandCopies j (c, true) - 1 - 1 = D.strandCopies j (c, true) - 2 by omega,
            show D.strandCopies j (c, true) - 1 + 1 = D.strandCopies j (c, true) by omega,
            sub_eq_zero] at h0
          simpa [upperLevel, hp] using h0.symm
      · have hz : ∀ g ≤ 2, g ≠ 1 →
            middleValue hj s i φ (c, 1, upperLevel j c g) = 0 := fun g hg hg' => by
          refine middleValue_eq_zero hD hi φ c (by omega) (hle g hg) (Or.inr ?_)
          rw [pointShaded_eq_xor hD c (by omega) (hle g hg)]
          rw [bandCentre, pointShaded_eq_xor hD c (by omega) (hle 1 (by omega))] at hc
          have : (1 + upperLevel j c g) % 2 = 1 - (1 + upperLevel j c 1) % 2 := by
            simp only [upperLevel]; split_ifs <;> omega
          rcases Nat.mod_two_eq_zero_or_one (1 + upperLevel j c 1) with e | e <;>
            cases hb : pointShaded hj s (c, 0, 0) <;> simp [hb, Nat.odd_iff, e, this] at hc ⊢
        rw [hz 0 (by omega) (by omega), hz 2 le_rfl (by omega)]
    · rw [middleValue_eq_zero hD hi φ c hX (hle 0 (by omega)) (Or.inl ?_),
        middleValue_eq_zero hD hi φ c hX (hle 2 le_rfl) (Or.inl ?_)] <;>
      · rintro (h' | ⟨-, h''⟩)
        · exact hX1 h'
        · exact hne _ (by omega) (by omega) h''

/-- An extension from the smaller cable has no jump across the band. -/
theorem isBandConstant_extendBand {F : Type*} [Zero F] (hi : 3 ≤ j i)
    (G : Fin D.numCrossings × ℕ × ℕ → F) : IsBandConstant j i (extendBand j i G) := by
  classical
  intro c
  refine ⟨fun h Y hY hne => ?_, fun h X hX => ?_⟩
  · have hn : ∀ g, g ≠ 1 → ¬ IsMiddle j i (c, g, Y) := by
      rintro g hg (⟨-, h'⟩ | ⟨h', h''⟩)
      exacts [hg h', hne h' h'']
    rw [extendBand, extendBand, if_neg (hn 0 (by omega)), if_neg (hn 2 (by omega))]
    simp [collapsePoint, h]
  · have hB := strandCopies_eq_apply (j := j) h
    have hm : ∀ g ≤ 2, g ≠ 1 → (IsMiddle j i (c, X, upperLevel j c g) ↔
        D.componentAt (c, false) = i ∧ X = 1) := fun g hg hg' => by
      refine ⟨?_, Or.inl⟩
      rintro (h' | ⟨-, h''⟩)
      · exact h'
      · simp only [upperLevel] at h''
        split_ifs at h'' <;> omega
    simp only [extendBand, hm 0 (by omega) (by omega), hm 2 le_rfl (by omega)]
    cases hp : D.isPositive c <;> simp [collapsePoint, upperLevel, h, hp]

/-- A function without jump across the band is known off the middle from the smaller cable. -/
theorem apply_liftPoint_collapsePoint {F : Type*} (hi : 3 ≤ j i)
    {G : Fin D.numCrossings × ℕ × ℕ → F} (hG : IsBandConstant j i G) (c : Fin D.numCrossings)
    {X Y : ℕ} (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true))
    (hP : ¬ IsMiddle j i (c, X, Y)) :
    G (liftPoint i (collapsePoint j i (c, X, Y))) = G (c, X, Y) := by
  simp only [IsMiddle, not_or, not_and] at hP
  obtain ⟨hP1, hP2⟩ := hP
  set X' := (liftPoint i (collapsePoint j i (c, X, Y))).2.1 with hX'
  set Y' := (liftPoint i (collapsePoint j i (c, X, Y))).2.2 with hY'
  rw [show liftPoint i (collapsePoint j i (c, X, Y)) = (c, X', Y') from rfl]
  have hXX : G (c, X', Y) = G (c, X, Y) := by
    by_cases h : D.componentAt (c, false) = i
    · have := hP1 h
      rcases Nat.eq_zero_or_pos X with rfl | h0
      · rw [show X' = 2 by simp [X', liftPoint, collapsePoint, h]]
        exact ((hG c).1 h Y hY hP2).symm
      · rw [show X' = X by simp [X', liftPoint, collapsePoint, h]; omega]
    · rw [show X' = X by simp [X', liftPoint, collapsePoint, h]]
  have hX'le : X' ≤ D.strandCopies j (c, false) := by
    have hl := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
    simp only [X', liftPoint, collapsePoint]; split_ifs <;> simp_all
    all_goals omega
  refine Eq.trans ?_ hXX
  by_cases h : D.componentAt (c, true) = i
  · have hB := strandCopies_eq_apply (j := j) h
    have hne := hP2 h
    cases hp : D.isPositive c
    · simp [upperLevel, hp] at hne
      rcases Nat.eq_zero_or_pos Y with rfl | h0
      · rw [show Y' = 2 by simp [Y', liftPoint, collapsePoint, h, hp]]
        simpa [upperLevel, hp] using ((hG c).2 h X' hX'le).symm
      · rw [show Y' = Y by simp [Y', liftPoint, collapsePoint, h, hp]; omega]
    · simp [upperLevel, hp] at hne
      rcases hY.eq_or_lt with rfl | h0
      · rw [show Y' = D.strandCopies j (c, true) - 2 by simp [Y', liftPoint, collapsePoint, h, hp]]
        simpa [upperLevel, hp] using ((hG c).2 h X' hX'le).symm
      · rw [show Y' = Y by simp [Y', liftPoint, collapsePoint, h, hp]; omega]
  · rw [show Y' = Y by simp [Y', liftPoint, collapsePoint, h]]

end Constant

section Sum

variable [Fact (Nat.Prime 3)]

open Classical in
/-- The sum of the straight weights of the potentials of a shaded cable. -/
def straightSum (s : (D.cable j).Shading) : ℂ :=
  ∑ u : s.potentials (ZMod 3),
    ∏ x, crossingWeight 3 2 (s.shaded (x, 0)) false (u.1 (x, 0) - u.1 (x, 2))

variable (hj : ∀ x, 0 < j x) {s : (D.cable j).Shading}

variable (j) in
/-- A function of the points on each slot, summed over the two corners beside it. -/
def cornerSum : (Fin D.numCrossings × ℕ × ℕ → ZMod 3) →ₗ[ZMod 3]
    (Fin (D.cable j).numCrossings × Fin 4 → ZMod 3) where
  toFun G x := G (D.cornerPoint j x) + G (D.cornerPoint j ((D.cable j).turn x))
  map_add' G H := funext fun x => by simp only [Pi.add_apply]; ring
  map_smul' r G := funext fun x => by simp [mul_add]

/-- A potential is determined by its values at the points of the grids. -/
theorem potentials_ext (hD : D.IsPlanar) {u u' : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3}
    (hu : u ∈ s.potentials (ZMod 3)) (hu' : u' ∈ s.potentials (ZMod 3))
    (h : ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
      pointValue hj s u (c, X, Y) = pointValue hj s u' (c, X, Y)) : u = u' := funext fun x => by
  rw [eq_pointValue_add (hj := hj) hD hu, eq_pointValue_add (hj := hj) hD hu']
  exact congrArg₂ (· + ·) (h _ _ _ (cornerPoint_le x).1 (cornerPoint_le x).2)
    (h _ _ _ (cornerPoint_le _).1 (cornerPoint_le _).2)

variable (s) in
/-- The differences along the arms at the crossings of the band with itself that have unshaded
centres, of values on the shaded middle regions. -/
def armMap (i : D.Component) : ({R // R ∈ shadedMiddle hj s i} → ZMod 3) →ₗ[ZMod 3]
    ({c // c ∈ unshadedCentres hj s i} → ZMod 3) :=
  (LinearMap.funLeft (ZMod 3) (ZMod 3) Subtype.val).comp
    ((armJump j).comp (middleValue hj s i))

/-- The value of the map of the arms at a crossing. -/
theorem armMap_apply (φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3)
    (c : {c // c ∈ unshadedCentres hj s i}) :
    armMap hj s i φ c = armJump j (middleValue hj s i φ) c.1 := rfl

/-- The values at the points of the potential of a supported function. -/
theorem pointValue_cornerSum (hD : D.IsPlanar) {G : Fin D.numCrossings × ℕ × ℕ → ZMod 3}
    (h0 : ∀ x, s.shaded x = false → G (D.cornerPoint j x) = 0) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true)) :
    pointValue hj s (cornerSum j G) (c, X, Y) = G (c, X, Y) :=
  pointValue_add_turn hD h0 c hX hY

/-- When oddly many parallels are passed under, all differences along the arms occur. -/
theorem surjective_armMap (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    Function.Surjective (armMap hj s i) := by
  classical
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro ψ hψ
  let lam : Fin D.numCrossings → ZMod 3 := fun c =>
    if h : c ∈ unshadedCentres hj s i then ψ (Pi.single ⟨c, h⟩ 1) else 0
  have hlam : ∀ c ∉ selfCrossings i, lam c = 0 := fun c hc =>
    dif_neg fun h => hc (mem_filter.1 h).1
  refine LinearMap.ext fun y => ?_
  have h0 := fun c : {c // c ∈ unshadedCentres hj s i} => by
    refine eq_zero_of_armJump_eq_zero (hj := hj) (s := s) hD hi hlam hodd (fun φ => ?_) c.2
    have h := LinearMap.congr_fun hψ φ
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply,
      LinearMap.pi_apply_eq_sum_univ ψ (armMap hj s i φ)] at h
    rw [← h, ← sum_subset (subset_univ (unshadedCentres hj s i)) ?_, ← sum_coe_sort]
    · refine sum_congr rfl fun d _ => ?_
      rw [show lam d = _ from dif_pos d.2, smul_eq_mul, mul_comm]
      congr 1
      exact congrArg ψ (funext fun e => by simp [Pi.single_apply, eq_comm])
    · intro d _ hd
      simp [lam, hd]
  rw [LinearMap.pi_apply_eq_sum_univ ψ y, LinearMap.zero_apply]
  refine sum_eq_zero fun c _ => ?_
  have := h0 c
  rw [show lam c = _ from dif_pos c.2] at this
  rw [show ψ (fun e => if c = e then (1 : ZMod 3) else 0) = ψ (Pi.single c 1) from
    congrArg ψ (funext fun e => by simp [Pi.single_apply, eq_comm]), this, smul_zero]

/-- The kernel of the arms is as large as shaded middle regions exceed unshaded centres. -/
theorem finrank_ker_armMap (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    finrank (ZMod 3) (LinearMap.ker (armMap hj s i)) + (unshadedCentres hj s i).card =
      (shadedMiddle hj s i).card := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (armMap hj s i)
  rw [LinearMap.range_eq_top.2 (surjective_armMap hj hD hi hodd), finrank_top,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe] at h
  omega

/-- Values on the shaded middle regions make a potential with these values at the points. -/
theorem middleValue_mem_potentials (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3) :
    cornerSum j (middleValue hj s i φ) ∈ s.potentials (ZMod 3) ∧
      ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
        pointValue hj s (cornerSum j (middleValue hj s i φ)) (c, X, Y) =
          middleValue hj s i φ (c, X, Y) := by
  have h0 : ∀ x, s.shaded x = false → middleValue hj s i φ (D.cornerPoint j x) = 0 :=
    fun x hx => middleValue_eq_zero hD hi φ _ (cornerPoint_le x).1 (cornerPoint_le x).2
      (Or.inr ((shaded_eq_pointShaded hD x).symm.trans hx))
  exact ⟨add_turn_mem_potentials hj (isGlued_middleValue φ) h0,
    fun c X Y hX hY => pointValue_add_turn hD h0 c hX hY⟩

/-- A potential of the smaller cable extended by zero on the middle is a potential. -/
theorem extendBand_mem_potentials (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {u : Fin (D.cable (bandLess j i)).numCrossings × Fin 4 → ZMod 3}
    (hu : u ∈ (bandLessShading hj hD hi s).potentials (ZMod 3)) :
    cornerSum j (extendBand j i (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u)) ∈
        s.potentials (ZMod 3) ∧
      ∀ c X Y, X ≤ D.strandCopies j (c, false) → Y ≤ D.strandCopies j (c, true) →
        pointValue hj s (cornerSum j
            (extendBand j i (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u)))
            (c, X, Y) =
          extendBand j i (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u)
            (c, X, Y) := by
  classical
  have h0 : ∀ x, s.shaded x = false → extendBand j i
      (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u)
      (D.cornerPoint j x) = 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := cornerPoint_le x
    rw [shaded_eq_pointShaded (hj := hj) hD] at hx
    generalize D.cornerPoint j x = P at h1 h2 hx
    obtain ⟨c, X, Y⟩ := P
    unfold extendBand
    split_ifs with hm
    · rfl
    · obtain ⟨h3, h4⟩ := collapsePoint_le (i := i) c h1 h2
      refine pointValue_eq_zero _ ?_
      exact (pointShaded_bandLessShading hj hD hi s c h3 h4).trans
        ((pointShaded_liftPoint_collapsePoint hj hD hi c h1 h2 hm).trans hx)
  exact ⟨add_turn_mem_potentials hj (isGlued_extendBand (isGlued_pointValue hD hu) hi) h0,
    fun c X Y hX hY => pointValue_add_turn hD h0 c hX hY⟩

/-- What has no jump across the band pairs to zero with the middle values of the kernel. -/
theorem cellForm_middleValue_eq_zero (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {G : Fin D.numCrossings × ℕ × ℕ → ZMod 3} (hG : IsBandConstant j i G)
    {φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3} (hφ : φ ∈ LinearMap.ker (armMap hj s i)) :
    cellForm hj s G (middleValue hj s i φ) = 0 := by
  rw [cellForm_eq_bandLess hD hi hG (isBandConstant_middleValue hD hi fun c hc =>
    congrFun (LinearMap.mem_ker.1 hφ) ⟨c, hc⟩)]
  rw [cellForm_congr (H' := 0) fun c X Y hX hY =>
    middleValue_eq_zero hD hi φ c (X := (liftPoint i (c, X, Y)).2.1)
      (Y := (liftPoint i (c, X, Y)).2.2) (liftPoint_le hi c hX hY).1 (liftPoint_le hi c hX hY).2
      (Or.inl (not_isMiddle_liftPoint (X := X) hi c hY)), map_zero]

/-- Orthogonality to the kernel of the arms leaves no jump across the band. -/
theorem isBandConstant_of_orthogonal (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    {u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3} (hu : u ∈ s.potentials (ZMod 3))
    (hperp : ∀ φ ∈ LinearMap.ker (armMap hj s i),
      cellForm hj s (pointValue hj s u) (middleValue hj s i φ) = 0) :
    IsBandConstant j i (pointValue hj s u) := by
  classical
  let L : {c // c ∈ unshadedCentres hj s i} →
      ({R // R ∈ shadedMiddle hj s i} → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
    fun c => (LinearMap.proj c).comp (armMap hj s i)
  have hK : (cellForm hj s (pointValue hj s u)).comp (middleValue hj s i) ∈
      Submodule.span (ZMod 3) (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun φ hφ => ?_
    exact LinearMap.mem_ker.2 (hperp φ (LinearMap.mem_ker.2 (funext fun c => by
      have := (Submodule.mem_iInf _).1 hφ c
      exact this)))
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hK
  refine isBandConstant_of_perp (hj := hj) (s := s) hD hi
    (fun c X Y _ _ h => pointValue_eq_zero _ h)
    (lam := fun c => if h : c ∈ unshadedCentres hj s i then l ⟨c, h⟩ else 0)
    (fun c hc => dif_neg fun h => hc (mem_filter.1 h).1)
    (isGlued_pointValue hD hu) (fun φ => ?_) hodd
  refine (LinearMap.congr_fun hl φ).symm.trans ?_
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ (sum_subset (subset_univ (unshadedCentres hj s i))
    fun c _ hc => by simp [hc])
  refine Eq.trans ?_ (sum_coe_sort (unshadedCentres hj s i) fun c =>
    (if h : c ∈ unshadedCentres hj s i then l ⟨c, h⟩ else 0) *
      armJump j (middleValue hj s i φ) c)
  exact sum_congr rfl fun c _ => by rw [dif_pos c.2]; rfl

/-- The middle values of a potential at the middle points are the values there. -/
theorem middleValue_pointValue (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3} (hu : u ∈ s.potentials (ZMod 3))
    (c : Fin D.numCrossings) {X Y : ℕ} (hX : X ≤ D.strandCopies j (c, false))
    (hY : Y ≤ D.strandCopies j (c, true)) (hm : IsMiddle j i (c, X, Y)) :
    middleValue hj s i (fun R => pointValue hj s u (regionPoint j R.1)) (c, X, Y) =
      pointValue hj s u (c, X, Y) := by
  have hR := (regionLabel_mem_middleRegions_iff hi c hY).2 hm
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := regionPoint_mem hi hR
  cases hs : pointShaded hj s (c, X, Y)
  · rw [middleValue_eq_zero hD hi _ c hX hY (Or.inr hs), pointValue_eq_zero _ hs]
  · have hmem : D.regionLabel j (c, X, Y) ∈ shadedMiddle hj s i :=
      mem_filter.2 ⟨hR,
        (pointShaded_eq_of_regionLabel_eq hD h1 h2 hX hY (h3 hj)).trans hs⟩
    rw [middleValue_apply, dif_pos hmem]
    have e1 := cornerPoint_cornerSlot hj _ h1 h2
    have e2 := cornerPoint_cornerSlot hj c hX hY
    have key := pointValue_eq_of_regionLabel_eq (hj := hj) hD hu
      (x := cornerSlot hj (regionPoint j (D.regionLabel j (c, X, Y))))
      (y := cornerSlot hj (c, X, Y))
      ((congrArg _ e1).trans ((h3 hj).trans (congrArg _ e2).symm))
    exact ((congrArg _ e1).symm.trans key).trans (congrArg _ e2)

/-- The middle values of a potential without jump across the band are in the kernel of the arms. -/
theorem regionValues_mem_ker_armMap (hD : D.IsPlanar) (hi : 3 ≤ j i)
    {u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3} (hu : u ∈ s.potentials (ZMod 3))
    (hbc : IsBandConstant j i (pointValue hj s u)) :
    (fun R : {R // R ∈ shadedMiddle hj s i} => pointValue hj s u (regionPoint j R.1)) ∈
      LinearMap.ker (armMap hj s i) := by
  refine LinearMap.mem_ker.2 (funext fun c => ?_)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_filter.1 c.2).1
  have hA := strandCopies_eq_apply (j := j) h1
  have hB := strandCopies_eq_apply (j := j) h2
  have hY : 0 < upperLevel j c.1 1 ∧ upperLevel j c.1 1 < D.strandCopies j (c.1, true) := by
    rw [upperLevel]; split_ifs <;> omega
  rw [armMap_apply, Pi.zero_apply]
  simp only [armJump, LinearMap.coe_mk, AddHom.coe_mk]
  rw [middleValue_pointValue hj hD hi hu c.1 (by omega) (by omega) (Or.inl ⟨h1, rfl⟩),
    middleValue_pointValue hj hD hi hu c.1 (by omega) (by omega) (Or.inl ⟨h1, rfl⟩), sub_eq_zero]
  have h := (hbc c.1).2 h2 1 (by omega)
  cases hp : D.isPositive c.1
  · simpa [upperLevel, hp] using h
  · simp only [upperLevel, hp, if_true, Nat.sub_zero] at h ⊢
    rw [show D.strandCopies j (c.1, true) - 1 - 1 = D.strandCopies j (c.1, true) - 2 by omega,
      show D.strandCopies j (c.1, true) - 1 + 1 = D.strandCopies j (c.1, true) by omega]
    exact h.symm

/-- The form on a potential of the smaller cable extended and middle values of the kernel. -/
theorem cellForm_extendBand_add_middleValue (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (G : Fin D.numCrossings × ℕ × ℕ → ZMod 3) {φ : {R // R ∈ shadedMiddle hj s i} → ZMod 3}
    (hφ : φ ∈ LinearMap.ker (armMap hj s i)) :
    cellForm hj s (extendBand j i G + middleValue hj s i φ)
        (extendBand j i G + middleValue hj s i φ) =
      cellForm (bandLess_pos hj hi) (bandLessShading hj hD hi s) G G := by
  have hbm : IsBandConstant j i (middleValue hj s i φ) :=
    isBandConstant_middleValue hD hi fun c hc => congrFun (LinearMap.mem_ker.1 hφ) ⟨c, hc⟩
  have hbe := isBandConstant_extendBand hi G
  simp only [map_add, LinearMap.add_apply]
  rw [cellForm_comm hj s (middleValue hj s i φ) (extendBand j i G),
    cellForm_middleValue_eq_zero hj hD hi hbe hφ, cellForm_middleValue_eq_zero hj hD hi hbm hφ,
    add_zero, add_zero, add_zero, cellForm_eq_bandLess hD hi hbe hbe]
  have hcongr : ∀ c X Y, X ≤ D.strandCopies (bandLess j i) (c, false) →
      Y ≤ D.strandCopies (bandLess j i) (c, true) →
      extendBand j i G (liftPoint i (c, X, Y)) = G (c, X, Y) := fun c X Y _ hY => by
    classical
    rw [extendBand, if_neg (not_isMiddle_liftPoint hi c hY)]
    exact congrArg _ (collapsePoint_liftPoint c hY)
  rw [cellForm_congr hcongr, cellForm_comm, cellForm_congr hcongr]

/-- The potentials orthogonal to the middle values of the kernel of the arms. -/
def IsOrthogonalToBand (s : (D.cable j).Shading) (i : D.Component)
    (v : s.potentials (ZMod 3)) : Prop :=
  ∀ φ ∈ LinearMap.ker (armMap hj s i),
    cellForm hj s (pointValue hj s v.1) (middleValue hj s i φ) = 0

/-- A potential of the smaller cable with middle values of the kernel of the arms added. -/
def bandExtension (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (p : (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i)) :
    s.potentials (ZMod 3) :=
  ⟨cornerSum j
        (extendBand j i (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) p.1.1)) +
      cornerSum j (middleValue hj s i p.2.1),
    Submodule.add_mem _ (extendBand_mem_potentials hj hD hi p.1.2).1
      (middleValue_mem_potentials hj hD hi p.2.1).1⟩

/-- The values at the points of a band extension. -/
theorem pointValue_bandExtension (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (p : (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i))
    (c : Fin D.numCrossings) (X Y : ℕ) (hX : X ≤ D.strandCopies j (c, false))
    (hY : Y ≤ D.strandCopies j (c, true)) :
    pointValue hj s (bandExtension hj hD hi p).1 (c, X, Y) =
      (extendBand j i (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) p.1.1) +
        middleValue hj s i p.2.1) (c, X, Y) := by
  rw [bandExtension, map_add, Pi.add_apply, Pi.add_apply,
    (extendBand_mem_potentials hj hD hi p.1.2).2 c X Y hX hY,
    (middleValue_mem_potentials hj hD hi p.2.1).2 c X Y hX hY]

/-- Band extensions are orthogonal to the band. -/
theorem isOrthogonalToBand_bandExtension (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (p : (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i)) :
    IsOrthogonalToBand hj s i (bandExtension hj hD hi p) := fun φ hφ => by
  rw [cellForm_comm, cellForm_congr (pointValue_bandExtension hj hD hi p), cellForm_comm, map_add,
    LinearMap.add_apply,
    cellForm_middleValue_eq_zero hj hD hi (isBandConstant_extendBand hi _) hφ,
    cellForm_middleValue_eq_zero hj hD hi (isBandConstant_middleValue hD hi fun c hc =>
      congrFun (LinearMap.mem_ker.1 p.2.2) ⟨c, hc⟩) hφ, add_zero]

/-- The form of a band extension is that on the smaller cable. -/
theorem cellForm_bandExtension (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (p : (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i)) :
    cellForm hj s (pointValue hj s (bandExtension hj hD hi p).1)
        (pointValue hj s (bandExtension hj hD hi p).1) =
      cellForm (bandLess_pos hj hi) (bandLessShading hj hD hi s)
        (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) p.1.1)
        (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) p.1.1) := by
  have h := pointValue_bandExtension hj hD hi p
  rw [cellForm_congr h, cellForm_comm, cellForm_congr h]
  exact cellForm_extendBand_add_middleValue hj hD hi _ p.2.2

/-- A potential orthogonal to the band has no jump across it. -/
theorem isBandConstant_of_isOrthogonalToBand (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (v : {v : s.potentials (ZMod 3) // IsOrthogonalToBand hj s i v}) :
    IsBandConstant j i (pointValue hj s v.1.1) :=
  isBandConstant_of_orthogonal hj hD hi hodd v.1.2 v.2

/-- Lifted values vanish on the unshaded points of the smaller cable. -/
theorem pointValue_liftPoint_eq_zero (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (u : Fin (D.cable j).numCrossings × Fin 4 → ZMod 3)
    (x : Fin (D.cable (bandLess j i)).numCrossings × Fin 4)
    (hx : (bandLessShading hj hD hi s).shaded x = false) :
    pointValue hj s u (liftPoint i (D.cornerPoint (bandLess j i) x)) = 0 :=
  pointValue_eq_zero u hx

/-- The potential of the smaller cable and the middle values of an orthogonal potential. -/
def bandRestriction (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (v : {v : s.potentials (ZMod 3) // IsOrthogonalToBand hj s i v}) :
    (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i) :=
  (⟨cornerSum (bandLess j i) (fun P => pointValue hj s v.1.1 (liftPoint i P)),
      add_turn_mem_potentials (bandLess_pos hj hi) (isGlued_comp_liftPoint
        (isGlued_pointValue hD v.1.2) hi fun c _ _ hX hY hP => apply_liftPoint_collapsePoint hi
          (isBandConstant_of_isOrthogonalToBand hj hD hi hodd v) c hX hY hP)
        (pointValue_liftPoint_eq_zero hj hD hi v.1.1)⟩,
    ⟨fun R => pointValue hj s v.1.1 (regionPoint j R.1), regionValues_mem_ker_armMap hj hD hi v.1.2
      (isBandConstant_of_isOrthogonalToBand hj hD hi hodd v)⟩)

/-- The values at the points of a band restriction are lifted ones. -/
theorem pointValue_bandRestriction (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (v : {v : s.potentials (ZMod 3) // IsOrthogonalToBand hj s i v}) (c : Fin D.numCrossings)
    (X Y : ℕ) (hX : X ≤ D.strandCopies (bandLess j i) (c, false))
    (hY : Y ≤ D.strandCopies (bandLess j i) (c, true)) :
    pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s)
        (bandRestriction hj hD hi hodd v).1.1 (c, X, Y) =
      pointValue hj s v.1.1 (liftPoint i (c, X, Y)) :=
  pointValue_cornerSum (bandLess_pos hj hi) hD
    (G := fun P => pointValue hj s v.1.1 (liftPoint i P))
    (pointValue_liftPoint_eq_zero hj hD hi v.1.1) c hX hY

/-- Restricting a band extension gives back the data. -/
theorem bandRestriction_bandExtension (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (p : (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i)) :
    bandRestriction hj hD hi hodd
      ⟨bandExtension hj hD hi p, isOrthogonalToBand_bandExtension hj hD hi p⟩ = p := by
  classical
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun R => ?_))
  · refine potentials_ext (bandLess_pos hj hi) hD (bandRestriction hj hD hi hodd _).1.2 p.1.2
      fun c X Y hX hY => ?_
    obtain ⟨h1, h2⟩ := liftPoint_le hi c hX hY
    have hn := not_isMiddle_liftPoint (j := j) (X := X) hi c hY
    rw [pointValue_bandRestriction hj hD hi hodd _ c X Y hX hY]
    refine (pointValue_bandExtension hj hD hi p c _ _ h1 h2).trans ?_
    show extendBand j i _ (liftPoint i (c, X, Y)) + middleValue hj s i p.2.1 _ = _
    rw [middleValue_eq_zero hD hi _ c h1 h2 (Or.inl hn), add_zero, extendBand, if_neg hn]
    exact congrArg _ (collapsePoint_liftPoint c hY)
  · obtain ⟨⟨h1, h2⟩, hm, -⟩ := regionPoint_mem hi (mem_filter.1 R.2).1
    refine (pointValue_bandExtension hj hD hi p _ _ _ h1 h2).trans ?_
    show extendBand j i _ (regionPoint j R.1) + middleValue hj s i p.2.1 _ = _
    rw [extendBand, if_pos hm, zero_add]
    exact middleValue_regionPoint hi _ R

/-- Extending a band restriction gives back the potential. -/
theorem bandExtension_bandRestriction (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0))
    (v : {v : s.potentials (ZMod 3) // IsOrthogonalToBand hj s i v}) :
    bandExtension hj hD hi (bandRestriction hj hD hi hodd v) = v.1 := by
  classical
  refine Subtype.ext ?_
  refine potentials_ext hj hD (bandExtension hj hD hi _).2 v.1.2 fun c X Y hX hY => ?_
  rw [pointValue_bandExtension hj hD hi _ c X Y hX hY, Pi.add_apply]
  unfold extendBand
  split_ifs with hm
  · rw [zero_add]
    exact middleValue_pointValue hj hD hi v.1.2 c hX hY hm
  · rw [middleValue_eq_zero hD hi _ c hX hY (Or.inl hm), add_zero]
    obtain ⟨h3, h4⟩ := collapsePoint_le (i := i) c hX hY
    exact (pointValue_bandRestriction hj hD hi hodd v _ _ _ h3 h4).trans
      (apply_liftPoint_collapsePoint hi (isBandConstant_of_isOrthogonalToBand hj hD hi hodd v) c
        hX hY hm)

/-- The potentials orthogonal to the band are those of the smaller cable with middle values of
the kernel of the arms added. -/
def orthogonalToBandEquiv (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    (bandLessShading hj hD hi s).potentials (ZMod 3) × LinearMap.ker (armMap hj s i) ≃
      {v : s.potentials (ZMod 3) // IsOrthogonalToBand hj s i v} where
  toFun p := ⟨bandExtension hj hD hi p, isOrthogonalToBand_bandExtension hj hD hi p⟩
  invFun := bandRestriction hj hD hi hodd
  left_inv := bandRestriction_bandExtension hj hD hi hodd
  right_inv v := Subtype.ext (bandExtension_bandRestriction hj hD hi hodd v)

/-- The straight sum of the cable is that of the smaller cable times the size of the kernel. -/
theorem straightSum_eq_card_mul (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    straightSum s = (3 : ℂ) ^ finrank (ZMod 3) (LinearMap.ker (armMap hj s i)) *
      straightSum (bandLessShading hj hD hi s) := by
  classical
  let e := orthogonalToBandEquiv hj (s := s) hD hi hodd
  let pv : s.potentials (ZMod 3) →ₗ[ZMod 3] (Fin D.numCrossings × ℕ × ℕ → ZMod 3) :=
    (pointValue hj s).comp (s.potentials (ZMod 3)).subtype
  let B := (cellForm hj s).compl₁₂ pv pv
  let ι : LinearMap.ker (armMap hj s i) →ₗ[ZMod 3] s.potentials (ZMod 3) :=
    LinearMap.codRestrict _
      ((cornerSum j).comp ((middleValue hj s i).comp (LinearMap.ker (armMap hj s i)).subtype))
      fun w => (middleValue_mem_potentials hj hD hi w.1).1
  have hB : ∀ v w, B v (ι w) = cellForm hj s (pointValue hj s v.1) (middleValue hj s i w.1) :=
    fun v w => cellForm_congr (middleValue_mem_potentials hj hD hi w.1).2
  have hQι : ∀ w, B (ι w) (ι w) = 0 := fun w => by
    rw [hB, cellForm_comm]
    refine (cellForm_congr (middleValue_mem_potentials hj hD hi w.1).2).trans ?_
    exact cellForm_middleValue_eq_zero hj hD hi (isBandConstant_middleValue hD hi fun c hc =>
      congrFun (LinearMap.mem_ker.1 w.2) ⟨c, hc⟩) w.2
  rw [straightSum, straightSum,
    sum_congr rfl fun v _ => prod_crossingWeight_cellForm (hj := hj) hD v.2]
  refine (sum_stdAddChar_eq_sum_orthogonal (fun v => B v v) B ι fun v w => ?_).trans ?_
  · have hc : B (ι w) v = B v (ι w) := cellForm_comm _ _ _ _
    simp only [map_add, LinearMap.add_apply, hc, hQι]
    ring
  rw [sum_subtype _ (p := IsOrthogonalToBand hj s i) (fun v => by
      simp only [mem_filter, mem_univ, true_and, hB, IsOrthogonalToBand]
      exact ⟨fun h φ hφ => h ⟨φ, hφ⟩, fun h w => h w.1 w.2⟩),
    ← e.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_crossingWeight_cellForm (hj := bandLess_pos hj hi) hD u.2,
    sum_congr rfl fun w _ => show ZMod.stdAddChar (B (e (u, w)).1 (e (u, w)).1) =
      ZMod.stdAddChar (cellForm (bandLess_pos hj hi) (bandLessShading hj hD hi s)
        (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u.1)
        (pointValue (bandLess_pos hj hi) (bandLessShading hj hD hi s) u.1)) from
      congrArg ZMod.stdAddChar (cellForm_bandExtension hj hD hi (u, w)), sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 3),
    Nat.card_zmod]
  push_cast
  rfl

/-- The bracket of a shaded cable by the sum over its potentials. -/
theorem bracketEval_cable_eq_straightSum {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (hD : D.IsPlanar)
    (hj : ∀ x, 0 < j x) (s : (D.cable j).Shading) :
    bracketEval a (D.cable j).kauffmanBracket =
        (∏ x, straightFactor a (s.shaded (x, 0))) *
          ((Real.sqrt 3 : ℂ) ^ (((D.cable j).numFreeCircles : ℤ) -
            finrank (ZMod 3) (s.potentials (ZMod 3))) * straightSum s) ∧
      bracketEval a (D.cable j).kauffmanBracket ≠ 0 := by
  classical
  have hP := isPlanar_cable hD hj
  have h := s.bracketEval_kauffmanBracket_eq_sum_markedState ha hP univ
  rw [compl_univ, powerset_empty, sum_singleton, card_empty, pow_zero, pow_zero, one_mul, one_mul,
    show (D.cable j).markedState univ ∅ = fun _ => 2 from
      funext fun x => by simp [UnorientedDiagram.markedState]] at h
  have hg := s.sqrt_mul_gaussValue 3 (fun _ => 2) (fun _ => false)
  simp only [Nat.cast_ofNat] at hg
  refine ⟨h.trans (congrArg _ hg), ?_⟩
  rw [h]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun x _ => ?_) (mul_ne_zero (by simp) fun h0 => ?_)
  · unfold straightFactor; split_ifs <;> simp
  · have h2 := s.normSq_gaussValue (p := 3) (by norm_num) hP (fun _ => 2) (fun _ => false)
    rw [h0, map_zero] at h2
    exact absurd h2.symm (div_ne_zero (zpow_ne_zero _ (by norm_num)) (by norm_num))

omit [Fact (Nat.Prime 3)] in
/-- Two parallels of a component that passes under an odd number of parallels in all can be
deleted at `exp (-5πi/12)`. -/
theorem bracketEval_cable_bandLess {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (-(5 * Real.pi * Complex.I) / 12)) (hD : D.IsPlanar)
    (hj : ∀ x, 0 < j x) (hi : 3 ≤ j i)
    (hodd : Odd (∑ c, if D.componentAt (c, false) = i then j (D.componentAt (c, true)) else 0)) :
    bracketEval a (D.cable j).kauffmanBracket =
      bracketEval a (D.cable (bandLess j i)).kauffmanBracket := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s⟩ := (isPlanar_cable hD hj).nonempty_shading
  obtain ⟨c₀, hc₀⟩ : ∃ c, D.componentAt (c, false) = i := by
    by_contra h
    push Not at h
    simp [h] at hodd
  have hj' := bandLess_pos hj hi
  have hfree : (D.cable j).numFreeCircles = (D.cable (bandLess j i)).numFreeCircles := by
    change (∑ x ∈ univ.filter (fun x => ∀ v, D.componentAt v = x → D.crossedCopies j v = 0), j x) =
      ∑ x ∈ univ.filter (fun x => ∀ v, D.componentAt v = x →
        D.crossedCopies (bandLess j i) v = 0), bandLess j i x
    have hiff : ∀ {k : D.Component → ℕ}, (∀ x, 0 < k x) → ∀ x,
        (∀ v, D.componentAt v = x → D.crossedCopies k v = 0) ↔ ∀ v, D.componentAt v ≠ x :=
      fun hk x => forall_congr' fun v => ⟨fun hv he => (crossedCopies_pos hk v).ne' (hv he),
        fun hv he => (hv he).elim⟩
    simp only [hiff hj, hiff hj']
    refine sum_congr rfl fun x hx => (Function.update_of_ne ?_ _ _).symm
    rintro rfl
    exact (mem_filter.1 hx).2 _ hc₀
  set e : (D.cable j).Shading → ℤ := fun t =>
    (finrank (ZMod 3) ((bandLessShading hj hD hi t).potentials (ZMod 3)) : ℤ) -
      finrank (ZMod 3) (t.potentials (ZMod 3)) +
      2 * finrank (ZMod 3) (LinearMap.ker (armMap hj t i)) with he
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
  have hscale : ∀ t : (D.cable j).Shading, bracketEval a (D.cable j).kauffmanBracket =
      (Real.sqrt 3 : ℂ) ^ e t * bracketEval a (D.cable (bandLess j i)).kauffmanBracket :=
    fun t => by
    rw [(bracketEval_cable_eq_straightSum ha hD hj t).1,
      (bracketEval_cable_eq_straightSum ha hD hj' (bandLessShading hj hD hi t)).1,
      prod_straightFactor_bandLess hD hi ha (hj := hj) (s := t),
      straightSum_eq_card_mul hj hD hi hodd (s := t), hfree,
      show (3 : ℂ) = (Real.sqrt 3 : ℂ) ^ (2 : ℤ) by
        rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    rw [← zpow_natCast ((Real.sqrt 3 : ℂ) ^ (2 : ℤ)), ← zpow_mul]
    simp only [e, sub_eq_add_neg, zpow_add₀ h3]
    have h4 : ∀ n : ℤ, (Real.sqrt 3 : ℂ) ^ n * (Real.sqrt 3 : ℂ) ^ (-n) = 1 := fun n => by
      rw [← zpow_add₀ h3, add_neg_cancel, zpow_zero]
    linear_combination -(h4 (finrank (ZMod 3) ((bandLessShading hj hD hi t).potentials (ZMod 3)))) *
      ((∏ x, straightFactor a ((bandLessShading hj hD hi t).shaded (x, 0))) *
        (Real.sqrt 3 : ℂ) ^ ((D.cable (bandLess j i)).numFreeCircles : ℤ) *
        (Real.sqrt 3 : ℂ) ^ (-(finrank (ZMod 3) (t.potentials (ZMod 3)) : ℤ)) *
        (Real.sqrt 3 : ℂ) ^ (2 * (finrank (ZMod 3) (LinearMap.ker (armMap hj t i)) : ℤ)) *
        straightSum (bandLessShading hj hD hi t))
  have hsum : e s + e s.swap = 0 := by
    have h1 := finrank_potentials_add_swap (F := ZMod 3) hD hj s
    have h2 := finrank_potentials_add_swap (F := ZMod 3) hD hj' (bandLessShading hj hD hi s)
    have h4 := numCrossings_add_selfCrossings hj hi
    have h5 := card_shadedMiddle_add_swap (hj := hj) (s := s) (i := i)
    have h6 := card_unshadedCentres_add_swap (hj := hj) (s := s) (i := i)
    have h7 := finrank_ker_armMap hj (s := s) hD hi hodd
    have h8 := finrank_ker_armMap hj (s := s.swap) hD hi hodd
    rw [← bandLessShading_swap] at h2
    simp only [e]
    omega
  have heq : e s = e s.swap := by
    have h := (hscale s).symm.trans (hscale s.swap)
    have h' := mul_right_cancel₀ (bracketEval_cable_eq_straightSum ha hD hj'
      (bandLessShading hj hD hi s)).2 h
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at h'
    exact zpow_right_injective₀ (by positivity)
      (fun h1 => by simp [Real.sqrt_eq_one] at h1) h'
  rw [hscale s, show e s = 0 by omega, zpow_zero, one_mul]

end Sum

end Canon.LinkDiagram

end
