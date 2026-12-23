/-
Programs for the kernel of the Johnson homomorphism in genus three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.GenusChecks
import Canon.Lemmas.StableMappingClass.Torelli.LevelTables
import Canon.Lemmas.StableMappingClass.Johnson.TauValues

/-!
# Programs in genus two and three

The maps of `Torelli.levelAutsTwo` and their inverses, extended along the three pairs of handles,
are the places of programs in genus three; the place `i` of the pair number `j` is `16 j + i`, the
pairs in the order `01`, `02`, `12`.  The pushes, and the conjugation rules of three systems of
four elements under the five twists and their inverses, are given as programs and checked on
tables.

## Main definitions and results

* `StableMappingClass.Kernel.pairWord`, `tripleWord`: programs as elements of the stabilisers.
* `StableMappingClass.Kernel.pairWord_conj`, `tripleWord_conj`, `tripleWord_conj_far`: the rules.
-/

open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (levelAutsTwo levelTablesTwo HandleFree)

/-- The maps of genus two fix the surface word. -/
theorem withInverses_levelAutsTwo_mem {φ : MulAut (HandleFree 2)}
    (h : φ ∈ withInverses levelAutsTwo) : φ ∈ wordStabilizer 2 := by
  obtain ⟨ψ, hψ, hφ⟩ := List.mem_flatMap.1 h
  have hψ' : ψ ∈ wordStabilizer 2 := by
    simp only [levelAutsTwo, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact SetLike.coe_mem _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl
  exacts [hψ', inv_mem hψ']

/-- A program in genus two. -/
def pairWord (l : List ℕ) : wordStabilizer 2 :=
  ⟨program (withInverses levelAutsTwo) l,
    program_mem (fun _ h => withInverses_levelAutsTwo_mem h) l⟩

/-- A joined program is the product. -/
theorem pairWord_append (l l' : List ℕ) : pairWord (l ++ l') = pairWord l * pairWord l' :=
  Subtype.ext (program_append _ l l')

/-- The inverse word gives the inverse. -/
theorem pairWord_invWord (l : List ℕ) : pairWord (invWord l) = (pairWord l)⁻¹ :=
  Subtype.ext (program_invWord _ l)

/-- The empty program is the unit. -/
theorem pairWord_nil : pairWord [] = 1 := rfl

/-- The pair of handles number `j`. -/
def pairEmb (j : Fin 3) : Fin 2 ↪o Fin 3 := Fin.succAboveOrderEmb j.rev

/-- The extension from the pair number `j`. -/
def pairExt (j : Fin 3) : wordStabilizer 2 →* wordStabilizer 3 :=
  Handles.stabExt (pairEmb j)

/-- The maps of genus two along the three pairs. -/
def tripleAuts : List (MulAut (HandleFree 3)) :=
  levelAutsTwo.map (Handles.ext (pairEmb 0)) ++ levelAutsTwo.map (Handles.ext (pairEmb 1)) ++
    levelAutsTwo.map (Handles.ext (pairEmb 2))

/-- Their tables. -/
def tripleTables : List (List (List ℕ) × List (List ℕ)) :=
  extPairs (pairEmb 0) levelTablesTwo ++ extPairs (pairEmb 1) levelTablesTwo ++
    extPairs (pairEmb 2) levelTablesTwo

/-- The maps of genus three fix the surface word. -/
theorem withInverses_tripleAuts_mem {φ : MulAut (HandleFree 3)}
    (h : φ ∈ withInverses tripleAuts) : φ ∈ wordStabilizer 3 := by
  simp only [tripleAuts, withInverses_append, withInverses_map, List.mem_append,
    List.mem_map] at h
  rcases h with (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) | ⟨ψ, hψ, rfl⟩ <;>
    exact Handles.ext_mem_wordStabilizer _ (withInverses_levelAutsTwo_mem hψ)

/-- A program in genus three. -/
def tripleWord (l : List ℕ) : wordStabilizer 3 :=
  ⟨program (withInverses tripleAuts) l,
    program_mem (fun _ h => withInverses_tripleAuts_mem h) l⟩

/-- A joined program is the product. -/
theorem tripleWord_append (l l' : List ℕ) :
    tripleWord (l ++ l') = tripleWord l * tripleWord l' :=
  Subtype.ext (program_append _ l l')

/-- The inverse word gives the inverse. -/
theorem tripleWord_invWord (l : List ℕ) : tripleWord (invWord l) = (tripleWord l)⁻¹ :=
  Subtype.ext (program_invWord _ l)

/-- Equal tables give equal programs in genus two. -/
theorem pairWord_eq {l l' : List ℕ}
    (he : programTable (2 * 2) (withInverseTables levelTablesTwo) l =
      programTable (2 * 2) (withInverseTables levelTablesTwo) l') : pairWord l = pairWord l' :=
  Subtype.ext (Torelli.program_levelAutsTwo he)

/-- Equal tables give equal programs in genus three. -/
theorem tripleWord_eq {l l' : List ℕ}
    (he : programTable (2 * 3) (withInverseTables tripleTables) l =
      programTable (2 * 3) (withInverseTables tripleTables) l') : tripleWord l = tripleWord l' :=
  Subtype.ext (program_eq (x := gen 3) (fun _ hi => gen_eq_one hi) closure_range_gen
    (represents_getD (((Torelli.tabled_levelAutsTwo.ext _).append
      (Torelli.tabled_levelAutsTwo.ext _)).append
        (Torelli.tabled_levelAutsTwo.ext _)).forall₂_withInverses) he)

/-- The places of the pair number `j`. -/
def shiftPlaces (j : ℕ) (l : List ℕ) : List ℕ := l.map fun i => 16 * j + i

/-- The extension from a pair as an automorphism. -/
theorem coe_pairExt (j : Fin 3) (γ : wordStabilizer 2) :
    (pairExt j γ : MulAut (HandleFree 3)) =
      Handles.ext (pairEmb j) (γ : MulAut (HandleFree 2)) := rfl

/-- A shifted program runs on one of three lists of equal length. -/
theorem program_three {G : Type*} [Group G] {E : Fin 3 → List (MulAut G)}
    (hE : ∀ i, (E i).length = 16) {l : List ℕ} (h : ∀ i ∈ l, i < 16) (j : Fin 3) :
    program (E 0 ++ E 1 ++ E 2) (shiftPlaces j l) = program (E j) l := by
  have hl : ∀ i, ∀ a ∈ l, a < (E i).length := fun i a ha => (hE i).symm ▸ h a ha
  fin_cases j
  · have := program_shift [] (E 0) (E 1 ++ E 2) (hl 0)
    simpa [shiftPlaces, List.append_assoc] using this
  · have := program_shift (E 0) (E 1) (E 2) (hl 1)
    simpa [shiftPlaces, hE] using this
  · have := program_shift (E 0 ++ E 1) (E 2) [] (hl 2)
    simpa [shiftPlaces, hE, List.append_assoc] using this

/-- The shifted programs are the extensions. -/
theorem tripleWord_shift {l : List ℕ} (h : ∀ i ∈ l, i < 16) (j : Fin 3) :
    tripleWord (shiftPlaces j l) = pairExt j (pairWord l) := by
  refine Subtype.ext ?_
  rw [coe_pairExt]
  change program (withInverses tripleAuts) (shiftPlaces j l) =
    Handles.ext (pairEmb j) (program (withInverses levelAutsTwo) l)
  rw [map_program, ← withInverses_map, show withInverses tripleAuts = _ from
    (withInverses_append _ _).trans (congrArg (· ++ _) (withInverses_append _ _))]
  exact program_three (E := fun i => withInverses (levelAutsTwo.map (Handles.ext (pairEmb i))))
    (fun i => by simp [length_withInverses, levelAutsTwo]) h j

/-! ### The data -/

/-- The pushes in genus two, in the order of the generators `a 0, a 1, b 0, b 1`: the last is the
bounding pair map of genus one, the others are its images under the half turns and the exchange,
inverted for the `a`. -/
def pushPlaces : List (List ℕ) :=
  [[0, 4, 0, 10, 13, 11, 1, 5, 1], [2, 6, 2, 13, 3, 7, 3], [10, 12, 11], [12]]

/-- The twist `levelD` in genus two. -/
def bandPlaces : List ℕ := [7, 5, 8, 4, 6]

/-- The half turns in genus two. -/
def turnPlaces : List (List ℕ) := [[0, 4, 0], [2, 6, 2]]

/-- The pushes of the handles `0` and `1` against the handle `2`. -/
def farPushPlaces : List (List ℕ) :=
  [shiftPlaces 1 (pushPlaces.getD 0 []), shiftPlaces 2 (pushPlaces.getD 0 []),
    shiftPlaces 1 (pushPlaces.getD 2 []), shiftPlaces 2 (pushPlaces.getD 2 [])]

/-- The pushes of the handle `2` along the four generators of the first two. -/
def loopPushPlaces : List (List ℕ) :=
  let u := shiftPlaces 1 (1 :: bandPlaces)
  let v := shiftPlaces 2 (1 :: bandPlaces)
  let r := shiftPlaces 0 (turnPlaces.getD 0 [])
  let r' := shiftPlaces 0 (turnPlaces.getD 1 [])
  [u, v, r ++ u ++ invWord r, r' ++ v ++ invWord r']

/-- A word in four programs. -/
def expand (x : List (List ℕ)) (w : List ℕ) : List ℕ :=
  w.flatMap fun c => if c % 2 = 0 then x.getD (c / 2) [] else invWord (x.getD (c / 2) [])

/-- The rules for `pushPlaces`: at `4 k + n` a word and a correction for the conjugate of the
element `n` by the place `k`. -/
def pairRules : List (List ℕ × List ℕ) :=
  [([0], []), ([2], []), ([4, 1], []), ([6], []), ([0], []), ([2], []), ([4, 0], []), ([6], []),
    ([0], []), ([2], []), ([4], []), ([6, 3], []), ([0], []), ([2], []), ([4], []), ([6, 2], []),
    ([0, 4], []), ([2], []), ([4], []), ([6], []), ([0, 5], []), ([2], []), ([4], []), ([6], []),
    ([0], []), ([2, 6], []), ([4], []), ([6], []), ([0], []), ([2, 7], []), ([4], []), ([6], []),
    ([0, 7, 3, 4, 0], [10, 15, 11, 15, 11, 11]), ([5, 1, 6, 2, 2], [10, 15, 11, 15, 11, 11]),
    ([5, 1, 6, 2, 4], [10, 15, 11, 15, 11, 11]), ([3, 4, 0], [10, 15, 11, 15, 11, 11]),
    ([5, 2, 6], [10, 10, 14, 10, 14, 11]), ([7, 3, 4, 0, 2], [10, 15, 11, 15, 11, 11]),
    ([7, 3, 4, 0, 4], [10, 15, 11, 15, 11, 11]), ([6, 5, 1, 6, 2], [10, 15, 11, 15, 11, 11])]

/-- The rules for `farPushPlaces`. -/
def farRules : List (List ℕ × List ℕ) :=
  [([0], []), ([2], []), ([4, 1], []), ([6], []), ([0], []), ([2], []), ([4, 0], []), ([6], []),
    ([0], []), ([2], []), ([4], []), ([6, 3], []), ([0], []), ([2], []), ([4], []), ([6, 2], []),
    ([0, 4], []), ([2], []), ([4], []), ([6], []), ([0, 5], []), ([2], []), ([4], []), ([6], []),
    ([0], []), ([2, 6], []), ([4], []), ([6], []), ([0], []), ([2, 7], []), ([4], []), ([6], []),
    ([3, 7, 0, 4, 0], [26, 30, 27]), ([2, 5, 1, 6, 2], [26, 31, 27]), ([1, 6, 2], [26, 31, 27]),
    ([3, 7, 0, 4, 6], [26, 30, 27]), ([5, 1, 6, 2, 0], [26, 31, 27]), ([7, 0, 4], [26, 30, 27]),
    ([4, 3, 7, 0, 4], [26, 30, 27]), ([5, 1, 6, 2, 6], [26, 31, 27])]

/-- The rules for `loopPushPlaces`. -/
def loopRules : List (List ℕ × List ℕ) :=
  [([0], []), ([2], []), ([1, 4], []), ([6], []), ([0], []), ([2], []), ([0, 4], []), ([6], []),
    ([0], []), ([2], []), ([4], []), ([3, 6], []), ([0], []), ([2], []), ([4], []), ([2, 6], []),
    ([0, 4], []), ([2], []), ([4], []), ([6], []), ([0, 5], []), ([2], []), ([4], []), ([6], []),
    ([0], []), ([2, 6], []), ([4], []), ([6], []), ([0], []), ([2, 7], []), ([4], []), ([6], []),
    ([0, 0, 4, 2, 7, 3, 3], [19]), ([2, 2, 6, 3, 5, 1, 2], [18]),
    ([2, 2, 6, 3, 5, 1, 1, 2, 2, 6, 3, 0, 4, 2, 7, 3, 3], [18]), ([3, 0, 4, 2, 7, 3, 6], [19]),
    ([0, 2, 2, 6, 3, 5, 1], [18]), ([0, 4, 2, 7, 3], [19]),
    ([0, 4, 2, 7, 3, 3, 4, 2, 7, 3, 3, 0, 4, 2, 2, 6, 3, 5, 1], [19]),
    ([2, 6, 3, 5, 1, 2, 6], [18])]

/-- The two sides of a rule on tables. -/
def checkRule (m : ℕ) (ts : List (List (List ℕ))) (x : List (List ℕ))
    (R : List (List ℕ × List ℕ)) (k n : ℕ) : Bool :=
  programTable m ts ([k] ++ x.getD n [] ++ [flip k]) ==
    programTable m ts (expand x (R.getD (4 * k + n) ([], [])).1 ++
      (R.getD (4 * k + n) ([], [])).2)

/-- The words of a list of rules have the exponents of the images under the twists. -/
def checkExponents (R : List (List ℕ × List ℕ)) : Bool :=
  (List.range 10).all fun k => (List.range 4).all fun n => (List.range 4).all fun i =>
    let w := (R.getD (4 * k + n) ([], [])).1
    let v := ((withInverseTables levelTablesTwo).getD k (idTable (2 * 2))).getD n []
    decide (w.all (· < 8)) && w.count (2 * i) + v.count (2 * i + 1) ==
      w.count (2 * i + 1) + v.count (2 * i)

/-- The rules of `pushPlaces` hold. -/
theorem pairWord_conj {k n : ℕ} (hk : k < 10) (hn : n < 4) :
    pairWord ([k] ++ pushPlaces.getD n [] ++ [flip k]) =
      pairWord (expand pushPlaces (pairRules.getD (4 * k + n) ([], [])).1 ++
        (pairRules.getD (4 * k + n) ([], [])).2) := by
  have h : ((List.range 10).all fun k => (List.range 4).all fun n =>
      checkRule (2 * 2) (withInverseTables levelTablesTwo) pushPlaces pairRules k n) = true := by
    decide +kernel
  exact pairWord_eq (eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk))
    n (List.mem_range.2 hn)))

/-- The rules of `farPushPlaces` hold. -/
theorem tripleWord_conj_far {k n : ℕ} (hk : k < 10) (hn : n < 4) :
    tripleWord ([k] ++ farPushPlaces.getD n [] ++ [flip k]) =
      tripleWord (expand farPushPlaces (farRules.getD (4 * k + n) ([], [])).1 ++
        (farRules.getD (4 * k + n) ([], [])).2) := by
  have h : ((List.range 10).all fun k => (List.range 4).all fun n =>
      checkRule (2 * 3) (withInverseTables tripleTables) farPushPlaces farRules k n) = true := by
    decide +kernel
  exact tripleWord_eq (eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk))
    n (List.mem_range.2 hn)))

/-- The rules of `loopPushPlaces` hold. -/
theorem tripleWord_conj {k n : ℕ} (hk : k < 10) (hn : n < 4) :
    tripleWord ([k] ++ loopPushPlaces.getD n [] ++ [flip k]) =
      tripleWord (expand loopPushPlaces (loopRules.getD (4 * k + n) ([], [])).1 ++
        (loopRules.getD (4 * k + n) ([], [])).2) := by
  have h : ((List.range 10).all fun k => (List.range 4).all fun n =>
      checkRule (2 * 3) (withInverseTables tripleTables) loopPushPlaces loopRules k n) = true := by
    decide +kernel
  exact tripleWord_eq (eq_of_beq (List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk))
    n (List.mem_range.2 hn)))

/-- The words of the three lists of rules have the exponents of the twists. -/
theorem checkExponents_rules :
    checkExponents pairRules = true ∧ checkExponents farRules = true ∧
      checkExponents loopRules = true := by
  decide +kernel

end StableMappingClass.Kernel
