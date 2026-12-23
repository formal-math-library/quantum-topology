/-
Shifting a row of neighbours until its images are long.
-/
import Canon.Lemmas.Surface.FatGraph.NeighbourRow
import Canon.Lemmas.Surface.FatGraph.RealisedComp
import Canon.Lemmas.Surface.FatGraph.SplitRealised
import Canon.Lemmas.Surface.FatGraph.Growth

/-!
# Shifts of a row

Reading a representative on its subdivision keeps a row of neighbours, and after enough of these
shifts the images of the row are longer than one dart.

* `Surface.FatGraph.FatMap.IsIrreducible.comm`: irreducibility of the two orders of a composite.
* `Surface.FatGraph.Shifted`, `Surface.FatGraph.exists_shifted_long`: the shifts.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

open FatMap

variable {G H : FatGraph}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- Irreducibility passes from one order of the factors to the other. -/
theorem FatMap.IsIrreducible.comm {p : FatMap G H} {h : FatMap H G}
    (hi : (h.comp p).IsIrreducible) (hp : ∀ e, ∃ d, e ∈ p.word d) :
    (p.comp h).IsIrreducible := by
  intro A hne hA hinv
  have hB : {e | ∃ a ∈ A, e ∈ h.word a} = Set.univ := by
    refine hi _ ?_ ?_ ?_
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨e, l, hl⟩ := List.exists_cons_of_ne_nil (h.word_ne_nil a)
      exact ⟨e, a, ha, by simp [hl]⟩
    · rintro e ⟨a, ha, he⟩
      refine ⟨H.τ a, hA a ha, ?_⟩
      rw [h.word_τ, revWalk, List.mem_map]
      exact ⟨e, List.mem_reverse.2 he, rfl⟩
    · rintro e ⟨a, ha, he⟩ l hl
      rw [comp_word, List.mem_flatMap] at hl
      obtain ⟨m, hm, hl⟩ := hl
      exact ⟨m, hinv a ha m (by rw [comp_word, List.mem_flatMap]; exact ⟨e, he, hm⟩), hl⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨e, he⟩ := hp x
  obtain ⟨a, ha, hea⟩ := hB.ge (Set.mem_univ e)
  exact hinv a ha x (by rw [comp_word, List.mem_flatMap]; exact ⟨e, hea, he⟩)

/-- In a map with a growth above one every dart runs into a longer image. -/
theorem FatMap.exists_long_iterate {g : FatMap G G} (hi : g.IsIrreducible) (h1 : 1 < g.growth)
    (c : G.Dart) : ∃ j, 1 < (g.word (g.base^[j] c)).length := by
  by_contra hc
  push Not at hc
  have hw : ∀ j, g.word (g.base^[j] c) = [g.base^[j + 1] c] := by
    intro j
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1
      (le_antisymm (hc j) (List.length_pos_of_ne_nil (g.word_ne_nil _)))
    rw [he, Function.iterate_succ_apply']
    simp [g.base_eq, he]
  have hA := hi {z | ∃ j, z = g.base^[j] c ∨ z = G.τ (g.base^[j] c)} ⟨c, 0, Or.inl rfl⟩
    (by rintro z ⟨j, rfl | rfl⟩
        exacts [⟨j, Or.inr rfl⟩, ⟨j, Or.inl (G.τ_τ _)⟩])
    (by rintro z ⟨j, rfl | rfl⟩ e he
        · rw [hw, List.mem_singleton] at he
          exact ⟨j + 1, Or.inl he⟩
        · simp only [g.word_τ, hw, revWalk, List.reverse_singleton, List.map_cons, List.map_nil,
            List.mem_singleton] at he
          exact ⟨j + 1, Or.inr he⟩)
  have : Nonempty G.Dart := ⟨c⟩
  refine absurd (growth_le (g := g) (r := 1) ⟨fun _ => 1, ⟨fun _ => one_pos, fun _ => rfl⟩,
    fun z => le_of_eq ?_⟩) (not_le.2 h1)
  obtain ⟨j, rfl | rfl⟩ := hA.ge (Set.mem_univ z) <;>
    simp [stretch, g.word_τ, revWalk, hw]

/-- The data carried through the shifts: a representative into which the given one is
semiconjugate by a map keeping a row of neighbours and their images of one length. -/
structure Shifted (f : HomeoMod o (∅ : Set S)) (g : FatMap G G) (x : G.Dart) (m : ℕ) where
  /-- The graph. -/
  G' : FatGraph
  /-- The representative. -/
  g' : FatMap G' G'
  /-- The semiconjugacy. -/
  s : FatMap G G'
  /-- It represents the class. -/
  represents : Represents g' f
  /-- It is irreducible. -/
  irreducible : g'.IsIrreducible
  /-- It has the growth of the given map. -/
  growth_eq : g'.growth = g.growth
  /-- It is semiconjugate. -/
  semiconj : ∀ j, (g'.iter j).comp s = s.comp (g.iter j)
  /-- The semiconjugacy keeps the darts at the vertices apart. -/
  base_injective : Function.Injective s.base
  /-- It keeps the rotation. -/
  base_σ : ∀ u, G'.σ (s.base u) = s.base (G.σ u)
  /-- It keeps the marking. -/
  base_marked : ∀ u, s.base u ∈ G'.marked ↔ u ∈ G.marked
  /-- The row stays a row of neighbours. -/
  adjacent : ∀ i < m, g'.Adjacent (s.base ((G.σ ^ i) x))
  /-- Its images have one length. -/
  length_eq : ∀ i ≤ m, (g'.word (s.base ((G.σ ^ i) x))).length = (g'.word (s.base x)).length

variable {x : G.Dart} {m : ℕ}

/-- The first shift. -/
def Shifted.start {g : FatMap G G} (hr : Represents g f) (hi : g.IsIrreducible)
    (hf : ∀ i < m, g.Adjacent ((G.σ ^ i) x)) : Shifted f g x m where
  G' := g.subdivision
  g' := g.split.comp g.unit
  s := g.split
  represents := Represents.shift_comp ((g.unit_comp_split).symm ▸ hr) (isRealised_split g)
  irreducible := isIrreducible_split_comp_unit hi
  growth_eq := growth_split_comp_unit g
  semiconj j := by rw [← iter_comm, unit_comp_split]
  base_injective u w h := first_injective _ h
  base_σ u := g.σ_first u
  base_marked u := g.first_mem_marked_iff u
  adjacent i hi' := ((hf i hi').unit).comp _
  length_eq i hi' := by
    show ((g.split.comp g.unit).word (g.first ((G.σ ^ i) x))).length =
      ((g.split.comp g.unit).word (g.first x)).length
    rw [split_comp_unit_word, split_comp_unit_word, over_first, over_first, base_pow_eq hf hi']

/-- One shift. -/
def Shifted.next {g : FatMap G G} (T : Shifted f g x m) : Shifted f g x m where
  G' := T.g'.subdivision
  g' := T.g'.split.comp T.g'.unit
  s := T.g'.split.comp T.s
  represents := Represents.shift_comp ((T.g'.unit_comp_split).symm ▸ T.represents)
    (isRealised_split _)
  irreducible := isIrreducible_split_comp_unit T.irreducible
  growth_eq := (growth_split_comp_unit T.g').trans T.growth_eq
  semiconj j := by
    rw [← comp_assoc, ← iter_comm, unit_comp_split, comp_assoc, T.semiconj, comp_assoc]
  base_injective u w h := T.base_injective (first_injective _ h)
  base_σ u := (T.g'.σ_first _).trans (congrArg T.g'.first (T.base_σ u))
  base_marked u := (T.g'.first_mem_marked_iff _).trans (T.base_marked u)
  adjacent i hi := ((T.adjacent i hi).unit).comp _
  length_eq i hi := by
    show ((T.g'.split.comp T.g'.unit).word (T.g'.first (T.s.base ((G.σ ^ i) x)))).length =
      ((T.g'.split.comp T.g'.unit).word (T.g'.first (T.s.base x))).length
    rw [split_comp_unit_word, split_comp_unit_word, over_first, over_first]
    have key : ∀ i ≤ m, T.g'.base (T.s.base ((G.σ ^ i) x)) = T.g'.base (T.s.base x) := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        have h := T.g'.lt_over _ _ (T.adjacent i (by omega)).1
        rw [over_first, over_first, T.base_σ] at h
        rw [pow_succ', Equiv.Perm.mul_apply, ← h]
        exact ih (by omega)
    rw [key i hi]

/-- After enough shifts the images of the row are longer than one dart. -/
theorem exists_shifted_long {g : FatMap G G} (hr : Represents g f) (hi : g.IsIrreducible)
    (h1 : 1 < g.growth) (hf : ∀ i < m, g.Adjacent ((G.σ ^ i) x)) :
    ∃ T : Shifted f g x m, 1 < (T.g'.word (T.s.base x)).length := by
  have key : ∀ (j : ℕ) (T : Shifted f g x m),
      1 < (T.g'.word (T.g'.base^[j] (T.s.base x))).length →
        ∃ T : Shifted f g x m, 1 < (T.g'.word (T.s.base x)).length := by
    intro j
    induction j with
    | zero => exact fun T h => ⟨T, h⟩
    | succ j ih =>
      intro T h
      refine ih T.next ?_
      have hit : ∀ j z, (T.g'.split.comp T.g'.unit).base^[j] (T.g'.first z) =
          T.g'.first (T.g'.base^[j] z) := by
        intro j
        induction j with
        | zero => exact fun z => rfl
        | succ j ihj =>
          intro z
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ihj (T.g'.base z)]
          exact congrArg _ (congrArg T.g'.first (T.g'.over_first z))
      show 1 < ((T.g'.split.comp T.g'.unit).word
        ((T.g'.split.comp T.g'.unit).base^[j] (T.g'.first (T.s.base x)))).length
      rw [hit, split_comp_unit_word, over_first, ← Function.iterate_succ_apply' T.g'.base j]
      exact lt_of_lt_of_eq h (T.g'.length_splitWord _).symm
  let T := Shifted.start hr hi hf
  obtain ⟨j, hj⟩ := T.g'.exists_long_iterate T.irreducible (T.growth_eq ▸ h1) (T.s.base x)
  exact key j T hj

end FatGraph

end Surface

end
