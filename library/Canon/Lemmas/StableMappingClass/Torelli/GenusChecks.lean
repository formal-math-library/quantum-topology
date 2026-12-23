/-
The automorphisms used by the checks in genus three and four.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FiniteGenerators
import Canon.Lemmas.StableMappingClass.Torelli.TwistTables

/-!
# The lists of genus three and four

A word `w` in the twists of genus three, numbered `0, …, 19` with the seed at `20` and its inverse
at `21`, gives the conjugate of the seed by `w`.  In genus `k` the list of twists is followed by
the twists and the seed of genus three along given triples of handles.

## Main results

* `StableMappingClass.WordTable.exists_finite_bpMap_conjugates`: finitely many conjugates of the
  bounding pair map generate all, given invariance in genus three and four.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

variable {k g : ℕ}

/-- The twists on all pairs of neighbouring handles. -/
def twistAuts (k : ℕ) : List (MulAut (FreeGroup (Fin k ⊕ Fin k))) :=
  (neighbourList k).flatMap fun U => (twistPairs.map TablePair.aut).map (Handles.ext U)

/-- Their tables. -/
def twistTables (k : ℕ) : List (List (List ℕ) × List (List ℕ)) :=
  (neighbourList k).flatMap fun U => extPairs U (twistPairs.map fun P => (P.images, P.preimages))

/-- The twists of genus three and the seed. -/
def blockAuts : List (MulAut (FreeGroup (Fin 3 ⊕ Fin 3))) := twistAuts 3 ++ [seedPair.aut]

/-- Their tables. -/
def blockTables : List (List (List ℕ) × List (List ℕ)) :=
  twistTables 3 ++ [(seedPair.images, seedPair.preimages)]

/-- The twists of genus `k`, then the twists and the seed of genus three along each triple. -/
def genusAuts (k : ℕ) (Ts : List (Fin 3 ↪o Fin k)) : List (MulAut (FreeGroup (Fin k ⊕ Fin k))) :=
  twistAuts k ++ Ts.flatMap fun T => blockAuts.map (Handles.ext T)

/-- Their tables. -/
def genusTables (k : ℕ) (Ts : List (Fin 3 ↪o Fin k)) : List (List (List ℕ) × List (List ℕ)) :=
  twistTables k ++ Ts.flatMap fun T => extPairs T blockTables

/-- The program of the conjugate of the seed by a word. -/
def conjugateWord (w : List ℕ) : List ℕ := w ++ 20 :: invWord w

/-- The conjugates of the seed by the words of `W`. -/
def conjugateSet (W : List (List ℕ)) : Set (MulAut (FreeGroup (Fin 3 ⊕ Fin 3))) :=
  (fun w => w * seedPair.aut * w⁻¹) '' (program (withInverses blockAuts) '' {w | w ∈ W})

/-- Twists along neighbours are tabled. -/
theorem tabled_twistTables (k : ℕ) : Tabled k (twistTables k) (twistAuts k) := by
  unfold twistTables twistAuts
  induction neighbourList k with
  | nil => exact .nil
  | cons U l ih => exact ((tabled_tablePairs twistPairs).ext U).append ih

/-- The twists and the seed of genus three are tabled. -/
theorem tabled_blockTables : Tabled 3 blockTables blockAuts :=
  (tabled_twistTables 3).append
    (.cons ⟨seedPair.represents, seedPair.represents_inv⟩ .nil)

/-- The list for genus `k` is tabled. -/
theorem tabled_genusTables (Ts : List (Fin 3 ↪o Fin k)) :
    Tabled k (genusTables k Ts) (genusAuts k Ts) := by
  refine (tabled_twistTables k).append ?_
  induction Ts with
  | nil => exact .nil
  | cons T l ih => exact (tabled_blockTables.ext T).append ih

/-- There are five twists for each pair of neighbours. -/
theorem length_twistAuts (k : ℕ) : (twistAuts k).length = 5 * (k - 1) := by
  simp [twistAuts, List.length_flatMap, twistPairs, neighbourList, mul_comm, List.sum_ofFn]

/-- Doubling a list doubles its length. -/
theorem length_withInverses {G : Type*} [Group G] (as : List (MulAut G)) :
    (withInverses as).length = 2 * as.length := by
  simp [withInverses, List.length_flatMap, mul_comm]

/-- Doubling respects joins. -/
theorem withInverses_append {G : Type*} [Group G] (as bs : List (MulAut G)) :
    withInverses (as ++ bs) = withInverses as ++ withInverses bs :=
  List.flatMap_append ..

/-- Doubling commutes with a homomorphism. -/
theorem withInverses_map {G H : Type*} [Group G] [Group H] (f : MulAut G →* MulAut H)
    (as : List (MulAut G)) : withInverses (as.map f) = (withInverses as).map f := by
  simp [withInverses, List.flatMap_map, List.map_flatMap]

/-- A program moved past the beginning of a list runs on the middle part. -/
theorem program_shift {G : Type*} [Group G] (A B C : List (MulAut G)) {l : List ℕ}
    (h : ∀ i ∈ l, i < B.length) :
    program (A ++ B ++ C) (l.map fun i => A.length + i) = program B l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, program, program, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    congr 1
    have hi := h i List.mem_cons_self
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]

/-- Every member of the doubled list fixes the word. -/
theorem withInverses_blockAuts_mem :
    ∀ φ ∈ withInverses blockAuts, φ ∈ wordStabilizer 3 := by
  intro φ hφ
  simp only [withInverses, blockAuts, twistAuts, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hφ
  obtain ⟨ψ, hψ, hφ⟩ := hφ
  have h : ψ ∈ wordStabilizer 3 := by
    rcases hψ with ⟨U, -, _, ⟨P, hP, rfl⟩, rfl⟩ | rfl
    · exact Handles.ext_mem_wordStabilizer U (twistPairs_mem hP)
    · exact seedPair_mem
  rcases hφ with rfl | rfl
  · exact h
  · exact inv_mem h

/-- **Finitely many conjugates of the bounding pair map generate all of them**, given the
certificates and generation of the stabiliser by the twists. -/
theorem exists_finite_bpMap_conjugates {W : List (List ℕ)} (h₁ : [] ∈ W)
    (h : ∀ k, k = 3 ∨ k = 4 → ∀ (U : Fin 2 ↪o Fin k), Handles.IsNeighbours U →
      ∀ β ∈ twistPairs.map TablePair.aut, ∀ y ∈ Handles.triples k (conjugateSet W),
        Handles.ext U β * y * (Handles.ext U β)⁻¹ ∈ Handles.triples k (conjugateSet W) ∧
        (Handles.ext U β)⁻¹ * y * Handles.ext U β ∈ Handles.triples k (conjugateSet W))
    (hg : 3 ≤ g)
    (hgen : wordStabilizer g ≤ Subgroup.closure
      (Handles.neighbourExtensions g {β | β ∈ twistPairs.map TablePair.aut})) :
    ∃ A : Set (MulAut (FreeGroup (Fin g ⊕ Fin g))), A.Finite ∧
      A ⊆ (fun σ => σ * Handles.ext (Handles.firstHandles hg) seedPair.aut * σ⁻¹) ''
        wordStabilizer g ∧
      Subgroup.closure A = Subgroup.closure
        ((fun σ => σ * Handles.ext (Handles.firstHandles hg) seedPair.aut * σ⁻¹) ''
          wordStabilizer g) := by
  refine Handles.exists_finite_conjugates_closure_eq hg (x := seedPair.aut)
    (W := program (withInverses blockAuts) '' {w | w ∈ W}) (W.finite_toSet.image _)
    ⟨[], h₁, rfl⟩ ?_ ?_ h hgen
  · rintro _ ⟨w, -, rfl⟩
    exact program_mem withInverses_blockAuts_mem w
  · intro β hβ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hβ
    exact twistPairs_mem hP

end StableMappingClass.WordTable
