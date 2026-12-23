/-
Tables of the level maps in genus two and three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Certificate
import Canon.Lemmas.StableMappingClass.Torelli.LevelMaps
import Canon.Lemmas.StableMappingClass.Torelli.TwistTables

/-!
# Tables of the level maps

The twists, the exchange, the bounding pair map and the separating twist of two handles as tables
of words; in genus three they are extended along the two pairs of neighbours.  Identities between
products of them are then checked by `decide`.

## Main results

* `StableMappingClass.Torelli.program_levelAutsTwo`, `program_levelAutsThree`: equal tables give
  equal products.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Torelli

open StableMappingClass.WordTable

/-- The exchange of two handles. -/
def swapPair : TablePair 2 where
  images := [[0, 4, 1, 5, 2, 4, 0, 5, 1], [0], [0, 4, 1, 5, 6, 4, 0, 5, 1], [4]]
  preimages := [[2], [6, 2, 7, 3, 0, 2, 6, 3, 7], [6], [6, 2, 7, 3, 4, 2, 6, 3, 7]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The bounding pair map in genus two. -/
def pivotPair : TablePair 2 where
  images := [[0, 4, 1, 5, 2, 6, 3, 0, 2, 7, 3, 4, 0, 5, 1], [0, 4, 1, 5, 2],
    [0, 4, 1, 5, 2, 6, 3, 4, 2, 7, 3, 4, 0, 5, 1], [6]]
  preimages := [[2, 7, 3, 4, 0, 5, 0, 4, 1, 5, 2, 6, 3], [2, 7, 3, 4, 0, 5, 1, 2, 6],
    [2, 7, 3, 4, 0, 5, 1, 4, 0, 4, 1, 5, 2, 6, 3], [6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twist about the first handle in genus two. -/
def firstSepPair : TablePair 2 where
  images := [[0, 4, 1, 5, 0, 4, 0, 5, 1], [2], [0, 4, 1, 4, 0, 5, 1], [6]]
  preimages := [[4, 0, 5, 0, 4, 1, 5], [2], [4, 0, 5, 1, 4, 0, 4, 1, 5], [6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The maps of genus two, at the even places of `withInverses levelAutsTwo`. -/
def levelAutsTwo : List (MulAut (HandleFree 2)) :=
  [(levelA 2 0 : MulAut (HandleFree 2)), (levelA 2 1 : MulAut (HandleFree 2)),
    (levelB 2 0 : MulAut (HandleFree 2)), (levelB 2 1 : MulAut (HandleFree 2)),
    (levelC 2 0 : MulAut (HandleFree 2)),
    (swapHandles 0 (by omega : 0 + 1 + 1 ≤ 2) : MulAut (HandleFree 2)),
    (bpMap 0 1 (by omega : 1 < 2) : MulAut (HandleFree 2)),
    (sepTwist 0 1 (by omega : 1 ≤ 2) : MulAut (HandleFree 2))]

/-- Their tables. -/
def levelTablesTwo : List (List (List ℕ) × List (List ℕ)) :=
  [twistFirstA, twistSecondA, twistFirstB, twistSecondB, twistBetween, swapPair, pivotPair,
    firstSepPair].map fun P => (P.images, P.preimages)

/-- A pair of tables is that of the automorphism if it is right on the generators. -/
theorem tablePair_aut_eq {k : ℕ} (P : TablePair k) {φ : MulAut (HandleFree k)}
    (h : ∀ y, φ (FreeGroup.of y) = eval (gen k) (P.images.getD (index k y) [])) : P.aut = φ :=
  Represents.eq closure_range_gen P.represents (represents_of_forall P.length_images h)

/-- The maps of genus two have these tables. -/
theorem tabled_levelAutsTwo : Tabled 2 levelTablesTwo levelAutsTwo := by
  have h0 : (0 : ℕ) < 2 := by omega
  have h1 : (1 : ℕ) < 2 := by omega
  have hA := And.intro (And.intro (levelA_apply (g := 2) h0 h0) (levelA_apply (g := 2) h0 h1))
    (And.intro (levelA_apply (g := 2) h1 h0) (levelA_apply (g := 2) h1 h1))
  have hB := And.intro (And.intro (levelB_apply (g := 2) h0 h0) (levelB_apply (g := 2) h0 h1))
    (And.intro (levelB_apply (g := 2) h1 h0) (levelB_apply (g := 2) h1 h1))
  have hC := And.intro (levelC_apply (g := 2) (k := 0) (by omega) h0)
    (levelC_apply (g := 2) (k := 0) (by omega) h1)
  have b₀ := bpMap_mem (g := 2) (p := 0) (h := 1) (hh := h1) (le_refl 0) (show 0 < 1 by omega)
  have b₁ := bpMap_pivot (g := 2) (p := 0) (h := 1) (hh := h1) (Nat.zero_le 1)
  have s₀ := sepTwist_mem (g := 2) (p := 0) (q := 1) (hq := by omega) (le_refl 0)
    (show 0 < 1 by omega)
  have s₁ := sepTwist_out (g := 2) (p := 0) (q := 1) (hq := by omega) h1 (Or.inr le_rfl)
  have x₀ := rot_inv_mem_fst (g := 2) (o := 0) (k := 1) (j := 1) (hq := by omega) (le_refl 0)
    (show 0 < 0 + 1 by omega)
  have x₁ := rot_inv_mem_snd (g := 2) (o := 0) (k := 1) (j := 1) (hq := by omega) (i := 1) le_rfl
    (by omega)
  simp only [pivotWord, Nat.zero_add, seg_single 0, show seg 2 0 1 = ⁅handleA 2 0, handleB 2 0⁆
    from seg_single 0] at b₀ b₁ s₀ x₀ x₁
  simp only [handleA, handleB, h0, h1, dif_pos, Fin.zero_eta, Fin.mk_one, gapWord, Nat.zero_add,
    if_pos, if_neg Nat.zero_ne_one, if_neg Nat.one_ne_zero] at hA hB hC b₀ b₁ s₀ s₁ x₀ x₁
  suffices h : levelAutsTwo = [twistFirstA, twistSecondA, twistFirstB, twistSecondB, twistBetween,
      swapPair, pivotPair, firstSepPair].map TablePair.aut by
    rw [h]
    exact tabled_tablePairs _
  simp only [levelAutsTwo, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (tablePair_aut_eq _ fun y => ?_).symm <;>
    rcases y with i | i <;> fin_cases i <;>
    simp [twistFirstA, twistSecondA, twistFirstB, twistSecondB, twistBetween, swapPair, pivotPair,
      firstSepPair, index, eval, letter, gen, swapHandles, hA, hB, hC, b₀, b₁, s₀, s₁,
      x₀, x₁, commutatorElement_def, mul_assoc]

/-- Equal tables give equal products in genus two. -/
theorem program_levelAutsTwo {l l' : List ℕ}
    (he : programTable (2 * 2) (withInverseTables levelTablesTwo) l =
      programTable (2 * 2) (withInverseTables levelTablesTwo) l') :
    program (withInverses levelAutsTwo) l = program (withInverses levelAutsTwo) l' :=
  program_eq (x := gen 2) (fun _ hi => gen_eq_one hi) closure_range_gen
    (represents_getD tabled_levelAutsTwo.forall₂_withInverses) he

/-- The maps of genus three: those of genus two along both pairs of neighbours. -/
def levelAutsThree : List (MulAut (HandleFree 3)) :=
  levelAutsTwo.map (Handles.ext (window 0 (show 0 + 2 ≤ 3 by omega))) ++
    levelAutsTwo.map (Handles.ext (window 1 (show 1 + 2 ≤ 3 by omega)))

/-- Their tables. -/
def levelTablesThree : List (List (List ℕ) × List (List ℕ)) :=
  extPairs (window 0 (show 0 + 2 ≤ 3 by omega)) levelTablesTwo ++
    extPairs (window 1 (show 1 + 2 ≤ 3 by omega)) levelTablesTwo

/-- Equal tables give equal products in genus three. -/
theorem program_levelAutsThree {l l' : List ℕ}
    (he : programTable (2 * 3) (withInverseTables levelTablesThree) l =
      programTable (2 * 3) (withInverseTables levelTablesThree) l') :
    program (withInverses levelAutsThree) l = program (withInverses levelAutsThree) l' :=
  program_eq (x := gen 3) (fun _ hi => gen_eq_one hi) closure_range_gen
    (represents_getD
      ((tabled_levelAutsTwo.ext _).append (tabled_levelAutsTwo.ext _)).forall₂_withInverses) he

end StableMappingClass.Torelli
