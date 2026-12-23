/-
Exact relations between the pushes and the twists of the last handles.
-/
import Canon.Lemmas.StableMappingClass.Torelli.LevelTables

/-!
# Relations of the level maps

The relations that pass from genus `n` to genus `n + 1`, each for every genus and every place of
the handles.  Those in two or three handles are checked on tables and carried along windows.

## Main results

* `StableMappingClass.Torelli.commute_push_levelA`, `commute_push_levelA_succ`,
  `commute_push_push`, `commute_push_ext_window`: what commutes with a push.
* `StableMappingClass.Torelli.levelB_mul_push`, `levelD_mul_pushB`: the push of a sum.
* `StableMappingClass.Torelli.bpMap_mul_conj_pushDefect`: the defect is the inverse of a bounding
  pair map, up to conjugation and a separating twist.
* `StableMappingClass.Torelli.halfTurn_pow_four`, `conj_halfTurn_levelD`: the half turn.
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer)
open StableMappingClass.Handles (ext)
open StableMappingClass.WordTable (program withInverses programTable)

variable {g : ℕ}

/-- The push along `a s` as a program in genus two. -/
def pushProgram : List ℕ := [7, 5, 8, 4, 6, 1, 3]

/-- The push along `b s` as a program in genus two. -/
def pushBProgram : List ℕ := [0, 4, 0] ++ pushProgram ++ [1, 5, 1]

/-- Programs are read off in genus two. -/
theorem program_pushProgram :
    program (withInverses levelAutsTwo) pushProgram = (push 2 0 : MulAut (HandleFree 2)) ∧
      program (withInverses levelAutsTwo) pushBProgram = (pushB 2 0 : MulAut (HandleFree 2)) := by
  simp [program, withInverses, levelAutsTwo, pushProgram, pushBProgram, push, pushB, levelD,
    halfTurn, mul_assoc]

/-! ### What commutes with a push -/

/-- The push commutes with the twist of its own handle. -/
theorem commute_push_levelA {s : ℕ} (hs : s + 1 < g) : Commute (push g s) (levelA g s) := by
  have h := program_levelAutsTwo (l := pushProgram ++ [0]) (l' := 0 :: pushProgram)
    (by decide +kernel)
  rw [WordTable.program_append, program_pushProgram.1] at h
  simp only [program, program_pushProgram.1] at h
  have e : Commute (push 2 0 : MulAut (HandleFree 2)) (levelA 2 0 : MulAut (HandleFree 2)) := by
    simpa [withInverses, levelAutsTwo, Commute, SemiconjBy] using h
  have := e.map (ext (window s (show s + 2 ≤ g from hs)))
  rw [ext_window_push _ (by omega), ext_window_levelA _ (by omega)] at this
  exact Subtype.ext this

/-- The push commutes with the twist of the moving handle. -/
theorem commute_push_levelA_succ {s : ℕ} (hs : s + 1 < g) :
    Commute (push g s) (levelA g (s + 1)) := by
  have h := program_levelAutsTwo (l := pushProgram ++ [2]) (l' := 2 :: pushProgram)
    (by decide +kernel)
  rw [WordTable.program_append, program_pushProgram.1] at h
  simp only [program, program_pushProgram.1] at h
  have e : Commute (push 2 0 : MulAut (HandleFree 2)) (levelA 2 1 : MulAut (HandleFree 2)) := by
    simpa [withInverses, levelAutsTwo, Commute, SemiconjBy] using h
  have := e.map (ext (window s (show s + 2 ≤ g from hs)))
  rw [ext_window_push _ (by omega), ext_window_levelA _ (by omega)] at this
  exact Subtype.ext this

/-- Neighbouring pushes commute. -/
theorem commute_push_push {r : ℕ} (hr : r + 2 < g) : Commute (push g (r + 1)) (push g r) := by
  have h := program_levelAutsThree (l := pushProgram.map (· + 16) ++ pushProgram)
    (l' := pushProgram ++ pushProgram.map (· + 16)) (by decide +kernel)
  rw [WordTable.program_append, WordTable.program_append] at h
  have e₁ : program (withInverses levelAutsThree) pushProgram =
      (push 3 0 : MulAut (HandleFree 3)) := by
    rw [← ext_window_push (show 0 + 2 ≤ 3 by omega) (show 0 + 1 < 2 by omega)]
    simp [program, withInverses, levelAutsThree, levelAutsTwo, pushProgram, push, levelD,
      mul_assoc]
  have e₂ : program (withInverses levelAutsThree) (pushProgram.map (· + 16)) =
      (push 3 1 : MulAut (HandleFree 3)) := by
    rw [← ext_window_push (show 1 + 2 ≤ 3 by omega) (show 0 + 1 < 2 by omega)]
    simp [program, withInverses, levelAutsThree, levelAutsTwo, pushProgram, push, levelD,
      mul_assoc]
  rw [e₁, e₂] at h
  have := Commute.map (show Commute _ _ from h) (ext (window r (show r + 3 ≤ g from hr)))
  rw [ext_window_push _ (by omega), ext_window_push _ (by omega)] at this
  exact Subtype.ext this

/-- The push commutes with everything supported below its handle. -/
theorem commute_push_ext_window {s r k : ℕ} (hs : s + 1 < g) (hk : r + k ≤ s)
    (h : r + k ≤ g) (α : MulAut (HandleFree k)) :
    Commute (push g s : MulAut (HandleFree g)) (ext (window r h) α) := by
  have h2 : s + 2 ≤ g := hs
  have e := ext_window_push h2 (show 0 + 1 < 2 by omega)
  rw [Nat.add_zero] at e
  rw [← e]
  exact commute_ext_window h2 h (Or.inl hk) _ α

/-- The push commutes with the extensions from the first handles below its own. -/
theorem commute_push_ext_firstHandles {s k : ℕ} (hs : s + 1 < g) (hk : k ≤ s)
    (α : MulAut (HandleFree k)) :
    Commute (push g s : MulAut (HandleFree g))
      (ext (Handles.firstHandles (show k ≤ g by omega)) α) := by
  rw [← window_zero]
  exact commute_push_ext_window hs (by omega) _ α

/-! ### The push of a sum -/

/-- The twist `levelB` carries the push along `a s` to the product of both pushes and the
twist. -/
theorem levelB_mul_push {s : ℕ} (hs : s + 1 < g) :
    levelB g s * push g s * (levelB g s)⁻¹ = push g s * pushB g s * levelA g (s + 1) := by
  have h := program_levelAutsTwo (l := [4] ++ pushProgram ++ [5])
    (l' := pushProgram ++ pushBProgram ++ [2]) (by decide +kernel)
  simp only [WordTable.program_append, program_pushProgram] at h
  have e : (levelB 2 0 : MulAut (HandleFree 2)) * (push 2 0 : MulAut (HandleFree 2)) *
      (levelB 2 0 : MulAut (HandleFree 2))⁻¹ = (push 2 0 : MulAut (HandleFree 2)) *
      (pushB 2 0 : MulAut (HandleFree 2)) * (levelA 2 1 : MulAut (HandleFree 2)) := by
    simpa [program, withInverses, levelAutsTwo] using h
  have := congrArg (ext (window s (show s + 2 ≤ g from hs))) e
  simp only [map_mul, map_inv, ext_window_levelA _ (show 1 < 2 by omega),
    ext_window_levelB _ (show 0 < 2 by omega), ext_window_push _ (show 0 + 1 < 2 by omega),
    ext_window_pushB _ (show 0 + 1 < 2 by omega), Nat.add_zero] at this
  exact Subtype.ext this

/-- The twist `levelD` adds the far push to the push along `b s`. -/
theorem levelD_mul_pushB {r : ℕ} (hr : r + 2 < g) :
    levelD g r * pushB g (r + 1) * (levelD g r)⁻¹ =
      (push g (r + 1))⁻¹ * pushB g (r + 1) * pushFar r hr * (levelA g (r + 2))⁻¹ := by
  have h := program_levelAutsThree
    (l := [7, 5, 8, 4, 6] ++ pushBProgram.map (· + 16) ++ [7, 5, 9, 4, 6])
    (l' := [18, 16, 23, 21, 25, 20, 22] ++ pushBProgram.map (· + 16) ++
      ([10] ++ pushProgram.map (· + 16) ++ [11]) ++ [19]) (by decide +kernel)
  have e : (levelD 3 0 : MulAut (HandleFree 3)) * (pushB 3 1 : MulAut (HandleFree 3)) *
      (levelD 3 0 : MulAut (HandleFree 3))⁻¹ =
      (push 3 1 : MulAut (HandleFree 3))⁻¹ * (pushB 3 1 : MulAut (HandleFree 3)) *
        (pushFar 0 (show 0 + 2 < 3 by omega) : MulAut (HandleFree 3)) *
        (levelA 3 2 : MulAut (HandleFree 3))⁻¹ := by
    have d := ext_window_levelD (show 0 + 2 ≤ 3 by omega) (show 0 + 1 < 2 by omega)
    have p := ext_window_push (show 1 + 2 ≤ 3 by omega) (show 0 + 1 < 2 by omega)
    have q := ext_window_pushB (show 1 + 2 ≤ 3 by omega) (show 0 + 1 < 2 by omega)
    have x := ext_window_swapHandles (show 0 + 2 ≤ 3 by omega) (show 0 + 1 + 1 ≤ 2 by omega)
    have a := ext_window_levelA (show 1 + 2 ≤ 3 by omega) (show 1 < 2 by omega)
    simp only [Nat.add_zero, Nat.reduceAdd] at d p q x a
    simp only [pushFar, Subgroup.coe_mul, InvMemClass.coe_inv, Nat.reduceAdd]
    rw [← d, ← p, ← q, ← x, ← a]
    simpa [program, withInverses, levelAutsThree, levelAutsTwo, pushProgram, pushBProgram, push,
      pushB, levelD, halfTurn, mul_assoc] using h
  have := congrArg (ext (window r (show r + 3 ≤ g from hr))) e
  simp only [map_mul, map_inv, ext_window_levelA _ (show 2 < 3 by omega),
    ext_window_levelD _ (show 0 + 1 < 3 by omega), ext_window_push _ (show 1 + 1 < 3 by omega),
    ext_window_pushB _ (show 1 + 1 < 3 by omega), ext_window_pushFar _ (show 0 + 2 < 3 by omega),
    Nat.add_zero] at this
  exact Subtype.ext this

/-- The defect of the pushes is carried by `defectMove` to the inverse of the bounding pair map
times the separating twist. -/
theorem bpMap_mul_conj_pushDefect {s : ℕ} (hs : s + 1 < g) :
    bpMap s (s + 1) hs * (defectMove g s * pushDefect g s * (defectMove g s)⁻¹) =
      sepTwist s (s + 1) hs.le := by
  have h := program_levelAutsTwo
    (l := [12] ++ ([2, 6, 6, 2, 7, 5, 8, 4, 6, 8, 0, 4, 3, 7, 8, 6, 0, 8, 1, 2, 6] ++
      (pushProgram ++ pushBProgram ++ WordTable.invWord pushProgram ++
        WordTable.invWord pushBProgram ++ [2, 2]) ++
      WordTable.invWord [2, 6, 6, 2, 7, 5, 8, 4, 6, 8, 0, 4, 3, 7, 8, 6, 0, 8, 1, 2, 6]))
    (l' := [14]) (by decide +kernel)
  simp only [WordTable.program_append, WordTable.program_invWord, program_pushProgram] at h
  have e : (bpMap 0 1 (show 1 < 2 by omega) : MulAut (HandleFree 2)) *
      ((defectMove 2 0 : MulAut (HandleFree 2)) * (pushDefect 2 0 : MulAut (HandleFree 2)) *
        (defectMove 2 0 : MulAut (HandleFree 2))⁻¹) =
      (sepTwist 0 1 (show 1 ≤ 2 by omega) : MulAut (HandleFree 2)) := by
    simpa [program, withInverses, levelAutsTwo, defectMove, pushDefect, levelD, mul_assoc] using h
  have := congrArg (ext (window s (show s + 2 ≤ g from hs))) e
  simp only [map_mul, map_inv, ext_window_bpMap _ (show 1 < 2 by omega),
    ext_window_defectMove _ (show 0 + 1 < 2 by omega),
    ext_window_pushDefect _ (show 0 + 1 < 2 by omega),
    ext_window_sepTwist _ (show 1 ≤ 2 by omega), Nat.add_zero] at this
  exact Subtype.ext this

/-! ### The half turn -/

/-- The braid relation of the two twists of a handle. -/
theorem levelA_levelB_braid {k : ℕ} (hk : k < g) :
    levelA g k * levelB g k * levelA g k = levelB g k * levelA g k * levelB g k := by
  refine ext_handles fun i hi => ?_
  simp only [Subgroup.coe_mul, MulAut.mul_apply, levelA_apply hk hi, levelB_apply hk hi]
  split_ifs with h
  · subst h
    simp only [map_mul, map_inv, levelA_apply hk hk, levelB_apply hk hk, if_pos]
    constructor <;> group
  · simp only [levelA_apply hk hi, levelB_apply hk hi, if_neg h, and_self]

/-- The half turn exchanges the twists of its handle. -/
theorem halfTurn_mul_levelA {k : ℕ} (hk : k < g) :
    halfTurn g k * levelA g k = levelB g k * halfTurn g k ∧
      halfTurn g k * levelB g k = levelA g k * halfTurn g k := by
  constructor
  · conv_lhs => rw [halfTurn, levelA_levelB_braid hk]
    simp only [halfTurn, mul_assoc]
  · conv_rhs => rw [halfTurn, levelA_levelB_braid hk]
    simp only [halfTurn, mul_assoc]

/-- The square of the half turn commutes with the twists of its handle. -/
theorem commute_halfTurn_sq {k : ℕ} (hk : k < g) :
    Commute (halfTurn g k ^ 2) (levelA g k) ∧ Commute (halfTurn g k ^ 2) (levelB g k) := by
  obtain ⟨h₁, h₂⟩ := halfTurn_mul_levelA hk
  constructor <;> rw [pow_two, Commute, SemiconjBy, mul_assoc]
  · rw [h₁, ← mul_assoc, h₂, mul_assoc]
  · rw [h₂, ← mul_assoc, h₁, mul_assoc]

/-- The fourth power of the half turn is the twist about its handle. -/
theorem halfTurn_pow_four {k : ℕ} (hk : k < g) :
    halfTurn g k ^ 4 = sepTwist k (k + 1) hk := by
  refine ext_handles fun i hi => ?_
  simp only [pow_succ, pow_zero, one_mul, Subgroup.coe_mul, MulAut.mul_apply]
  rcases eq_or_ne i k with rfl | hne
  · simp only [halfTurn_apply hk, map_mul, map_inv,
      (sepTwist_mem (hq := hk) le_rfl (Nat.lt_succ_self i)).1, seg_single, commutatorElement_def]
    constructor <;> group
  · simp only [halfTurn_out hk hi hne,
      (sepTwist_out (hq := hk) hi (show i < k ∨ k + 1 ≤ i by omega)).1, and_self]

/-- The half turn of the moving handle carries `levelD` to a conjugate of `levelB`. -/
theorem conj_halfTurn_levelD {s : ℕ} (hs : s + 1 < g) :
    (halfTurn g (s + 1))⁻¹ * levelD g s * halfTurn g (s + 1) =
      push g s * levelB g (s + 1) * (push g s)⁻¹ := by
  have h := program_levelAutsTwo (l := [3, 7, 3] ++ [7, 5, 8, 4, 6] ++ [2, 6, 2])
    (l' := pushProgram ++ [6] ++ WordTable.invWord pushProgram) (by decide +kernel)
  simp only [WordTable.program_append, WordTable.program_invWord, program_pushProgram] at h
  have e : (halfTurn 2 1 : MulAut (HandleFree 2))⁻¹ * (levelD 2 0 : MulAut (HandleFree 2)) *
      (halfTurn 2 1 : MulAut (HandleFree 2)) = (push 2 0 : MulAut (HandleFree 2)) *
      (levelB 2 1 : MulAut (HandleFree 2)) * (push 2 0 : MulAut (HandleFree 2))⁻¹ := by
    simpa [program, withInverses, levelAutsTwo, halfTurn, levelD, mul_assoc] using h
  have := congrArg (ext (window s (show s + 2 ≤ g from hs))) e
  simp only [map_mul, map_inv, ext_window_halfTurn _ (show 1 < 2 by omega),
    ext_window_levelB _ (show 1 < 2 by omega), ext_window_levelD _ (show 0 + 1 < 2 by omega),
    ext_window_push _ (show 0 + 1 < 2 by omega), Nat.add_zero] at this
  exact Subtype.ext this

/-- Up to conjugation the square of the half turn inverts the push, modulo the defect. -/
theorem conj_halfTurn_sq_push {s : ℕ} (hs : s + 1 < g) :
    levelD g s * (halfTurn g (s + 1) ^ 2 * push g s * (halfTurn g (s + 1) ^ 2)⁻¹ * push g s) *
        (levelD g s)⁻¹ =
      levelB g s * levelA g s * levelD g s * levelC g s * levelA g (s + 1) * levelB g (s + 1) *
        (pushDefect g s)⁻¹ *
        (levelB g s * levelA g s * levelD g s * levelC g s * levelA g (s + 1) *
          levelB g (s + 1))⁻¹ := by
  have h := program_levelAutsTwo
    (l := [7, 5, 8, 4, 6] ++ ([2, 6, 2, 2, 6, 2] ++ pushProgram ++ [3, 7, 3, 3, 7, 3] ++
      pushProgram) ++ [7, 5, 9, 4, 6])
    (l' := [4, 0, 7, 5, 8, 4, 6, 8, 2, 6] ++ ([3, 3] ++ pushBProgram ++ pushProgram ++
      WordTable.invWord pushBProgram ++ WordTable.invWord pushProgram) ++
      WordTable.invWord [4, 0, 7, 5, 8, 4, 6, 8, 2, 6]) (by decide +kernel)
  simp only [WordTable.program_append, WordTable.program_invWord, program_pushProgram] at h
  have e : (levelD 2 0 : MulAut (HandleFree 2)) *
      ((halfTurn 2 1 : MulAut (HandleFree 2)) * (halfTurn 2 1 : MulAut (HandleFree 2)) *
        (push 2 0 : MulAut (HandleFree 2)) *
        ((halfTurn 2 1 : MulAut (HandleFree 2)) * (halfTurn 2 1 : MulAut (HandleFree 2)))⁻¹ *
        (push 2 0 : MulAut (HandleFree 2))) * (levelD 2 0 : MulAut (HandleFree 2))⁻¹ =
      (levelB 2 0 : MulAut (HandleFree 2)) * (levelA 2 0 : MulAut (HandleFree 2)) *
        (levelD 2 0 : MulAut (HandleFree 2)) * (levelC 2 0 : MulAut (HandleFree 2)) *
        (levelA 2 1 : MulAut (HandleFree 2)) * (levelB 2 1 : MulAut (HandleFree 2)) *
        (pushDefect 2 0 : MulAut (HandleFree 2))⁻¹ *
        ((levelB 2 0 : MulAut (HandleFree 2)) * (levelA 2 0 : MulAut (HandleFree 2)) *
          (levelD 2 0 : MulAut (HandleFree 2)) * (levelC 2 0 : MulAut (HandleFree 2)) *
          (levelA 2 1 : MulAut (HandleFree 2)) * (levelB 2 1 : MulAut (HandleFree 2)))⁻¹ := by
    simpa [program, withInverses, levelAutsTwo, halfTurn, pushDefect, levelD, mul_assoc] using h
  have := congrArg (ext (window s (show s + 2 ≤ g from hs))) e
  simp only [map_mul, map_inv, ext_window_levelA _ (show 0 < 2 by omega),
    ext_window_levelA _ (show 1 < 2 by omega), ext_window_levelB _ (show 0 < 2 by omega),
    ext_window_levelB _ (show 1 < 2 by omega), ext_window_levelC _ (show 0 + 1 < 2 by omega),
    ext_window_levelD _ (show 0 + 1 < 2 by omega), ext_window_halfTurn _ (show 1 < 2 by omega),
    ext_window_push _ (show 0 + 1 < 2 by omega),
    ext_window_pushDefect _ (show 0 + 1 < 2 by omega), Nat.add_zero] at this
  rw [pow_two]
  exact Subtype.ext this

end StableMappingClass.Torelli
