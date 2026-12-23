/-
The tables of the twists in genus two and of the bounding pair map of genus one in genus three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.PairPrograms
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps

/-!
# The tabled generators

Letters are `2 i` and `2 i + 1` for the `i`-th of `a 0, a 1, …, b 0, b 1, …`.  In genus two the five
twists are those about the curves of a chain: `b ↦ b a⁻¹` and `a ↦ a b` in each handle, and the
one about the curve through both handles.  In genus three the seed is the bounding pair map
`bpMap 0 1`.

## Main definitions

* `StableMappingClass.WordTable.twistPairs`: the five twists.
* `StableMappingClass.WordTable.seedPair`: the seed.
* `StableMappingClass.WordTable.neighbourList`: the pairs of neighbouring handles.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- The twist `b 0 ↦ b 0 (a 0)⁻¹`. -/
def twistFirstA : TablePair 2 where
  images := [[0], [2], [4, 1], [6]]
  preimages := [[0], [2], [4, 0], [6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twist `a 0 ↦ a 0 b 0`. -/
def twistFirstB : TablePair 2 where
  images := [[0, 4], [2], [4], [6]]
  preimages := [[0, 5], [2], [4], [6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twist `b 1 ↦ b 1 (a 1)⁻¹`. -/
def twistSecondA : TablePair 2 where
  images := [[0], [2], [4], [6, 3]]
  preimages := [[0], [2], [4], [6, 2]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twist `a 1 ↦ a 1 b 1`. -/
def twistSecondB : TablePair 2 where
  images := [[0], [2, 6], [4], [6]]
  preimages := [[0], [2, 7], [4], [6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twist about the curve through both handles: with `u = (a 0)⁻¹ (b 0)⁻¹ a 1 b 1` it sends
`a 0, a 1, b 0, b 1` to `a 0 u⁻¹, u a 1, u b 0, b 1 u⁻¹`. -/
def twistBetween : TablePair 2 where
  images := [[0, 7, 3, 4, 0], [1, 5, 2, 6, 2], [1, 5, 2, 6, 4], [3, 4, 0]]
  preimages := [[5, 2, 6], [7, 3, 4, 0, 2], [7, 3, 4, 0, 4], [6, 1, 5, 2, 6]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The twists in genus two whose extensions to neighbouring handles are used as generators. -/
def twistPairs : List (TablePair 2) :=
  [twistFirstA, twistFirstB, twistSecondA, twistSecondB, twistBetween]

/-- The twists fix the surface word. -/
theorem twistPairs_mem {P : TablePair 2} (hP : P ∈ twistPairs) : P.aut ∈ wordStabilizer 2 := by
  simp only [twistPairs, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl <;> exact TablePair.aut_mem _ (by decide +kernel)

/-- The seed: the bounding pair map of genus one in genus three. -/
def seedPair : TablePair 3 where
  images := [[0, 6, 1, 7, 2, 8, 3, 0, 2, 9, 3, 6, 0, 7, 1], [0, 6, 1, 7, 2], [4],
    [0, 6, 1, 7, 2, 8, 3, 6, 2, 9, 3, 6, 0, 7, 1], [8], [10]]
  preimages := [[2, 9, 3, 6, 0, 7, 0, 6, 1, 7, 2, 8, 3], [2, 9, 3, 6, 0, 7, 1, 2, 8], [4],
    [2, 9, 3, 6, 0, 7, 1, 6, 0, 6, 1, 7, 2, 8, 3], [8], [10]]
  length_images := le_rfl
  length_preimages := le_rfl
  images_preimages := by decide +kernel
  preimages_images := by decide +kernel

/-- The seed is the standard bounding pair map of genus one. -/
theorem seedPair_aut :
    seedPair.aut = (Torelli.bpMap 0 1 (by omega : 1 < 3) : MulAut (Torelli.HandleFree 3)) := by
  refine Represents.eq closure_range_gen seedPair.represents
    (represents_of_forall seedPair.length_images fun y => ?_)
  have h₀ := Torelli.bpMap_mem (g := 3) (p := 0) (h := 1) (hh := by omega) (le_refl 0)
    (show 0 < 1 by omega)
  have h₁ := Torelli.bpMap_pivot (g := 3) (p := 0) (h := 1) (hh := by omega) (Nat.zero_le 1)
  have h₂ := Torelli.bpMap_out (g := 3) (p := 0) (h := 1) (hh := by omega) (i := 2) (by omega)
    (Or.inr (by omega))
  simp only [Torelli.pivotWord, Torelli.seg_single 0] at h₀ h₁
  simp only [Torelli.handleA, Torelli.handleB, show (0 : ℕ) < 3 by omega,
    show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega, dif_pos, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h₀ h₁ h₂
  rcases y with i | i <;> fin_cases i <;>
    simp [seedPair, index, eval, letter, gen, h₀, h₁, h₂, commutatorElement_def, mul_assoc]

/-- The seed fixes the surface word. -/
theorem seedPair_mem : seedPair.aut ∈ wordStabilizer 3 :=
  seedPair_aut ▸ SetLike.coe_mem _

/-- The pairs of neighbouring handles, from the first one. -/
def neighbourList (k : ℕ) : List (Fin 2 ↪o Fin k) :=
  List.ofFn fun j : Fin (k - 1) => OrderEmbedding.ofStrictMono
    ![⟨j, by omega⟩, ⟨j + 1, by omega⟩] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def])

/-- Every pair of neighbours is in the list, at the place of its lower handle. -/
theorem mem_neighbourList {k : ℕ} {U : Fin 2 ↪o Fin k} (hU : Handles.IsNeighbours U) :
    U ∈ neighbourList k := by
  have h : (U 0 : ℕ) < k - 1 := by
    have := (U 1).isLt
    have := hU
    unfold Handles.IsNeighbours at this
    omega
  refine (List.mem_ofFn' _ _).2 ⟨⟨U 0, h⟩, eq_of_apply_zero_eq ?_ hU ?_⟩
  · rfl
  · rfl

end StableMappingClass.WordTable
