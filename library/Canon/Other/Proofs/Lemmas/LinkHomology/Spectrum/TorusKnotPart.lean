import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Generators
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.TorusKnotThreeFour
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorExistence

/-!
# Forty-eight generators of the quantum degree `11` of a diagram of the `(3, 4)` torus knot

The generators of the table are labellings of the three-strand closure with eight crossings. Between
them the differential is the covering relation of the table; with the class of twenty-eight
generators of height two they cut a part out of the Khovanov functor.
-/

noncomputable section

namespace Canon

namespace LinkHomology

namespace TorusKnotPart

open SquareModel LinkDiagram

/-- The edges of the code, sixteen bits to a slot. -/
def edges : ℕ :=
  0x1600070003001a0015001c00000011000e001f001b0012000d001400180009 <<< 256 |||
    0x000600170013000a0005000c00100001001e000f000b0002001d000400080019

/-- The slots labelled `x` of each generator of the table. -/
def labelMasks : List ℕ :=
  [
    2358, 3233857728, 0, 155139894, 3233857728, 3233857728, 905972031, 0, 2633785344, 3233860086,
    40032, 2358, 4294964937, 3388997622, 905969673, 155139894, 3388995264, 3233860086,
    1061107209, 905972031, 4139827401, 155137536, 4139829759, 3388997622, 905969673, 40032,
    3388995264, 2358, 4294964937, 1610612892, 2633785344, 2633785344, 4139827401, 1610612892,
    155137536, 4139829759, 3388997622, 4139829759, 3388997622, 906009705, 3388997622, 4294964937,
    2633787702, 4294964937, 4294964937, 4139829759, 1765750428, 4139829759]

/-- The state and labels of each generator of the table. -/
def tableCode (g : Fin 48) : ℕ × ℕ :=
  (stateIndex (vertexState (SquareTable.vertex g)), labelMasks.getD g 0)

/-- The states and labels of the class. -/
def classCodes : List (ℕ × ℕ) :=
  [
    (5, 2358), (5, 3233857728), (12, 0), (65, 155139894), (65, 3233857728), (68, 3233857728),
    (68, 905972031), (129, 0), (136, 2633785344), (10, 4244398236), (10, 50529027), (17, 606006),
    (17, 3233857728), (20, 3233857728), (20, 1060505919), (33, 0), (34, 10288224),
    (34, 50529027), (40, 10248192), (40, 50529027), (80, 3233857728), (80, 906575679), (96, 0),
    (130, 2633825376), (130, 50529027), (136, 50529027), (160, 1620901116), (160, 50529027)]

/-- The states the checks run over: those of the table and of the class, and those just below a
generator of height four. -/
def states : List ℕ :=
  [5, 7, 10, 11, 12, 13, 17, 20, 33, 34, 40, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 80, 96,
    129, 130, 133, 134, 136, 137, 140, 141, 160, 193, 194, 196, 197, 198]

theorem edge_eq :
    ∀ x, slotIndex (torusThreeFour.edge x) = entry edges (slotIndex x) := by
  decide +kernel

theorem numFreeCircles_eq : torusThreeFour.numFreeCircles = 0 := rfl

theorem numPositive_eq : torusThreeFour.numPositive = 8 := by decide +kernel

theorem states_isValidState : states.all (isValidState (entry edges) 8) = true := by
  decide +kernel

theorem isValidState_of_mem {T : ℕ} (h : T ∈ states) : isValidState (entry edges) 8 T = true :=
  List.all_eq_true.1 states_isValidState T h

theorem tableCode_isGenerator : ∀ g, isLabelling (entry edges) 8 (tableCode g).1 (tableCode g).2 &&
    (tableCode g).1.blt (2 ^ 8) && decide ((tableCode g).1 ∈ states) &&
    decide (codeDegree (entry edges) 8 (tableCode g) = 3) = true := by
  decide +kernel

theorem classCodes_isGenerator : classCodes.all (fun c =>
    isLabelling (entry edges) 8 c.1 c.2 && c.1.blt (2 ^ 8) &&
    decide (c.1 ∈ states) && decide (codeDegree (entry edges) 8 c = 3) &&
    decide (((List.range 8).filter (hasBit c.1)).length = 2)) = true := by
  decide +kernel

theorem nodup_classCodes : classCodes.Nodup := by decide +kernel

theorem tableCode_injective : Function.Injective tableCode := by
  unfold Function.Injective
  decide +kernel

theorem mem_successors_tableCode_iff : ∀ g h, (decide (tableCode g ∈
    successors (entry edges) 8 (tableCode h)) == SquareTable.covers g h) = true := by
  decide +kernel

theorem mem_classCodes_iff : ∀ g, (decide (tableCode g ∈ classCodes) ==
    decide ((vertexState (SquareTable.vertex g)).card = 2)) = true := by
  decide +kernel

/-- Below a generator of height four only generators of the table. -/
theorem predecessors_closed : ∀ g, (vertexState (SquareTable.vertex g)).card = 4 →
    ((List.range 8).all fun a => !hasBit (tableCode g).1 a ||
      decide ((tableCode g).1 ^^^ 2 ^ a ∈ states) &&
        (unions (((List.range 32).map
          (circleMask (entry edges) 8 ((tableCode g).1 ^^^ 2 ^ a))).dedup)).all fun l =>
          !decide (tableCode g ∈ successors (entry edges) 8 ((tableCode g).1 ^^^ 2 ^ a, l)) ||
            decide (((tableCode g).1 ^^^ 2 ^ a, l) ∈ List.ofFn tableCode)) = true := by
  decide +kernel

/-- Below a generator of height three the class has only generators of the table. -/
theorem classCodes_closed : ∀ g, (vertexState (SquareTable.vertex g)).card = 3 →
    (classCodes.all fun c => !decide (tableCode g ∈ successors (entry edges) 8 c) ||
      decide (c ∈ List.ofFn tableCode)) = true := by
  decide +kernel

/-- Every pair is joined to an even number of the class. -/
theorem classCodes_even : ((classCodes.flatMap (successors (entry edges) 8)).all fun z =>
    Nat.beq ((classCodes.countP fun c => decide (z ∈ successors (entry edges) 8 c)) % 2) 0)
      = true := by
  decide +kernel


theorem exists_tableGenerator (g : Fin 48) :
    ∃ x : KhovanovGenerator torusThreeFour.toUnorientedDiagram, generatorCode x = tableCode g := by
  have h := tableCode_isGenerator g
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact exists_generatorCode edge_eq numFreeCircles_eq h.1.1.2 h.1.1.1

/-- The generators of the table. -/
def tableGenerator (g : Fin 48) : KhovanovGenerator torusThreeFour.toUnorientedDiagram :=
  (exists_tableGenerator g).choose

theorem generatorCode_tableGenerator (g : Fin 48) :
    generatorCode (tableGenerator g) = tableCode g :=
  (exists_tableGenerator g).choose_spec

theorem tableGenerator_injective : Function.Injective tableGenerator := fun g h e =>
  tableCode_injective (by rw [← generatorCode_tableGenerator, e, generatorCode_tableGenerator])

theorem state_tableGenerator (g : Fin 48) :
    (tableGenerator g).state = vertexState (SquareTable.vertex g) :=
  stateIndex_injective (congrArg Prod.fst (generatorCode_tableGenerator g))

theorem isValidState_tableGenerator (g : Fin 48) :
    isValidState (entry edges) 8 (stateIndex (tableGenerator g).state) = true := by
  have h := tableCode_isGenerator g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [show stateIndex (tableGenerator g).state = (tableCode g).1 from
    congrArg Prod.fst (generatorCode_tableGenerator g)]
  exact isValidState_of_mem h.1.2

theorem quantumDegree_eq (x : KhovanovGenerator torusThreeFour.toUnorientedDiagram)
    (hv : isValidState (entry edges) 8 (stateIndex x.state) = true)
    (hd : codeDegree (entry edges) 8 (generatorCode x) = 3) : x.quantumDegree = 11 := by
  simp only [isValidState, Bool.and_eq_true] at hv
  rw [KhovanovGenerator.quantumDegree, numPositive_eq, numNegative_torusThreeFour,
    bracketDegree_eq_codeDegree edge_eq numFreeCircles_eq x hv.1]
  exact (congrArg (fun d : ℤ => d + (8 : ℕ) - 2 * (0 : ℕ)) hd).trans (by norm_num)

theorem quantumDegree_tableGenerator (g : Fin 48) : (tableGenerator g).quantumDegree = 11 := by
  have h := tableCode_isGenerator g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact quantumDegree_eq _ (isValidState_tableGenerator g)
    (by rw [generatorCode_tableGenerator]; exact h.2)

/-- Between generators of the table the differential is the covering relation. -/
theorem differential_tableGenerator_ne_zero_iff (g h : Fin 48) :
    khovanovDifferential ℤ torusThreeFour (Pi.single (tableGenerator h) 1) (tableGenerator g) ≠ 0 ↔
      SquareTable.covers g h = true := by
  rw [khovanovDifferential, bracketDifferential_ne_zero_iff_mem_successors edge_eq
    numFreeCircles_eq (isValidState_tableGenerator h), generatorCode_tableGenerator,
    generatorCode_tableGenerator, ← eq_of_beq (mem_successors_tableCode_iff g h),
    decide_eq_true_eq]

/-- All that the differential joins to a generator of height four is in the table. -/
theorem exists_tableGenerator_of_differential {g : Fin 48}
    (hg : (vertexState (SquareTable.vertex g)).card = 4)
    {y : KhovanovGenerator torusThreeFour.toUnorientedDiagram}
    (hy : khovanovDifferential ℤ torusThreeFour (Pi.single y 1) (tableGenerator g) ≠ 0) :
    ∃ h, tableGenerator h = y := by
  obtain ⟨a, ha, hs, -⟩ := (bracketDifferential_ne_zero_iff numFreeCircles_eq _ _).1 hy
  have hT : (tableCode g).1 = stateIndex y.state ||| 2 ^ (a : ℕ) := by
    rw [← congrArg Prod.fst (generatorCode_tableGenerator g), ← stateIndex_insert]
    exact congrArg stateIndex hs
  have hT' : (tableCode g).1 ^^^ 2 ^ (a : ℕ) = stateIndex y.state := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [hT, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : (a : ℕ) = i
    · subst hi; simp [testBit_stateIndex, ha]
    · simp [hi]
  have h := predecessors_closed g hg
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, hasBit_eq] at h
  obtain ⟨hv, hall⟩ := (h a a.isLt).resolve_left
    (by simp [hT, testBit_stateIndex])
  rw [hT'] at hv hall
  replace hv := isValidState_of_mem hv
  have hM := isClosed_of_isValidState hv
  have hl := labelIndex_mem_unions (isClassTable_circleMask edge_eq hM)
    (fun x z => slotLabels_congr y)
  have hd := (bracketDifferential_ne_zero_iff_mem_successors edge_eq numFreeCircles_eq hv).1 hy
  rw [generatorCode_tableGenerator] at hd
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 ((hall _ hl).resolve_left (not_not_intro hd))
  exact ⟨k, generatorCode_injective numFreeCircles_eq
    ((generatorCode_tableGenerator k).trans hk)⟩

theorem exists_squareClass :
    ∃ s : Finset (KhovanovGenerator torusThreeFour.toUnorientedDiagram),
      ∀ x, x ∈ s ↔ generatorCode x ∈ classCodes :=
  ⟨Finset.univ.filter fun x => generatorCode x ∈ classCodes, by simp⟩

/-- The class: twenty-eight generators of height two. Being chosen by its members, it does not
unfold to a search through all generators. -/
def squareClass : Finset (KhovanovGenerator torusThreeFour.toUnorientedDiagram) :=
  exists_squareClass.choose

theorem mem_squareClass {x : KhovanovGenerator torusThreeFour.toUnorientedDiagram} :
    x ∈ squareClass ↔ generatorCode x ∈ classCodes :=
  exists_squareClass.choose_spec x

theorem classCode_spec {x : KhovanovGenerator torusThreeFour.toUnorientedDiagram}
    (hx : x ∈ squareClass) : isValidState (entry edges) 8 (stateIndex x.state) = true ∧
      x.state.card = 2 ∧ x.quantumDegree = 11 := by
  have h := List.all_eq_true.1 classCodes_isGenerator _ (mem_squareClass.1 hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isValidState_of_mem h.1.1.2, (length_filter_hasBit x.state).symm.trans h.2,
    quantumDegree_eq x (isValidState_of_mem h.1.1.2) h.1.2⟩

theorem tableGenerator_mem_squareClass_iff (g : Fin 48) :
    tableGenerator g ∈ squareClass ↔ (vertexState (SquareTable.vertex g)).card = 2 := by
  have h := eq_of_beq (mem_classCodes_iff g)
  rw [decide_eq_decide] at h
  rw [mem_squareClass, generatorCode_tableGenerator]
  exact h

/-- What the class joins to a generator of height three is in the table. -/
theorem exists_tableGenerator_of_mem_squareClass {g : Fin 48}
    (hg : (vertexState (SquareTable.vertex g)).card = 3)
    {y : KhovanovGenerator torusThreeFour.toUnorientedDiagram} (hy : y ∈ squareClass)
    (hd : khovanovDifferential ℤ torusThreeFour (Pi.single y 1) (tableGenerator g) ≠ 0) :
    ∃ h, tableGenerator h = y := by
  have h := List.all_eq_true.1 (classCodes_closed g hg) _ (mem_squareClass.1 hy)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  have hd' := (bracketDifferential_ne_zero_iff_mem_successors edge_eq numFreeCircles_eq
    (classCode_spec hy).1).1 hd
  rw [generatorCode_tableGenerator] at hd'
  obtain ⟨k, hk⟩ := List.mem_ofFn.1 (h.resolve_left (not_not_intro hd'))
  exact ⟨k, generatorCode_injective numFreeCircles_eq
    ((generatorCode_tableGenerator k).trans hk)⟩

/-- Every generator is joined to an even number of the class. -/
theorem even_card_squareClass (x : KhovanovGenerator torusThreeFour.toUnorientedDiagram) :
    Even (squareClass.filter fun y =>
      khovanovDifferential ℤ torusThreeFour (Pi.single y 1) x ≠ 0).card := by
  let p : ℕ × ℕ → Bool := fun c => decide (generatorCode x ∈ successors (entry edges) 8 c)
  have hcount : (squareClass.filter fun y =>
      khovanovDifferential ℤ torusThreeFour (Pi.single y 1) x ≠ 0).card = classCodes.countP p := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (nodup_classCodes.filter _),
      ← Finset.card_image_of_injective _ (generatorCode_injective numFreeCircles_eq)]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter, p,
      decide_eq_true_eq]
    constructor
    · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
      exact ⟨mem_squareClass.1 hy, (bracketDifferential_ne_zero_iff_mem_successors edge_eq
        numFreeCircles_eq (classCode_spec hy).1).1 hd⟩
    · rintro ⟨hc, hs⟩
      have h := List.all_eq_true.1 classCodes_isGenerator c hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨y, hy⟩ := exists_generatorCode edge_eq numFreeCircles_eq h.1.1.1.2 h.1.1.1.1
      have hmem : y ∈ squareClass := mem_squareClass.2 (by rw [hy]; exact hc)
      exact ⟨y, ⟨hmem, (bracketDifferential_ne_zero_iff_mem_successors edge_eq numFreeCircles_eq
        (classCode_spec hmem).1).2 (by rw [hy]; exact hs)⟩, hy⟩
  rw [hcount]
  by_cases hz : generatorCode x ∈ classCodes.flatMap (successors (entry edges) 8)
  · have h := List.all_eq_true.1 classCodes_even _ hz
    simp only [Nat.beq_eq] at h
    exact Nat.even_iff.2 h
  · rw [List.countP_eq_zero.2 fun c hc hp => hz (List.mem_flatMap.2 ⟨c, hc, of_decide_eq_true hp⟩)]
    exact ⟨0, rfl⟩

end TorusKnotPart

end LinkHomology

end Canon

end
