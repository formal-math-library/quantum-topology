/-
Growth, irreducibility and tightness read in the subdivision of a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Composition

/-!
# The map of a subdivided fat map

A fat map is the composite of its subdivision and the map dart to dart.  A fat map of a graph to
itself, read on its subdivision, sends every strand to the path of the strands of the dart under
it.  It has the same growth, and it is irreducible with the first map.  The map from the
subdivision to the target is tight with the map itself.

* `Surface.FatGraph.FatMap.unit_comp_split`: the map is the composite of the two parts.
* `Surface.FatGraph.FatMap.growth_eq_of_word_eq`: the growth is kept.
* `Surface.FatGraph.FatMap.isIrreducible_of_word_eq`: irreducibility is kept.
* `Surface.FatGraph.FatMap.isTight_unit_iff`: tightness is kept.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

section SelfMap

variable {g : FatMap G G} {g' : FatMap g.subdivision g.subdivision}
  (hw : ∀ s, g'.word s = g.split.word (Strand.over s))
include hw

omit hw in
/-- The sum over the strands of a dart. -/
theorem stretch_split (w : g.subdivision.Dart → ℝ) (d : G.Dart) :
    g.split.stretch w d = ∑ i : Fin (g.word d).length, w ⟨d, i⟩ := by
  show ((g.splitWord d).map w).sum = _
  rw [splitWord, List.map_ofFn, List.sum_ofFn]
  rfl

omit hw in
/-- The image of a dart is measured strand by strand. -/
theorem stretch_eq_sum (w : G.Dart → ℝ) (d : G.Dart) :
    g.stretch w d = ∑ i : Fin (g.word d).length, w (Strand.over (⟨d, i⟩ : g.Strands)) := by
  show ((g.word d).map w).sum = _
  conv_lhs => rw [← List.ofFn_getElem (xs := g.word d), List.map_ofFn, List.sum_ofFn]
  rfl

/-- The lengths bounded by a factor correspond. -/
theorem growthLE_iff_of_word_eq (r : ℝ) : g'.GrowthLE r ↔ g.GrowthLE r := by
  have hst : ∀ (w : g.subdivision.Dart → ℝ) s,
      g'.stretch w s = g.split.stretch w (Strand.over s) :=
    fun w s => by rw [stretch, stretch, hw]
  constructor
  · rintro ⟨w, ⟨hpos, hrev⟩, hle⟩
    refine ⟨fun d => g.split.stretch w d, ⟨fun d => ?_, fun d => ?_⟩, fun d => ?_⟩
    · simp only [stretch_split]
      exact Finset.sum_pos (fun i _ => hpos _)
        ⟨⟨0, List.length_pos_of_ne_nil (g.word_ne_nil d)⟩, Finset.mem_univ _⟩
    · show g.split.stretch w (G.τ d) = g.split.stretch w d
      simp only [stretch, g.split.word_τ, revWalk, List.map_map, List.map_reverse,
        List.sum_reverse]
      exact congrArg List.sum (List.map_congr_left fun s _ => hrev s)
    · show g.stretch _ d ≤ r * g.split.stretch w d
      rw [stretch_eq_sum, stretch_split w d, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hst w ⟨d, i⟩).symm.le.trans (hle _)
  · rintro ⟨w, ⟨hpos, hrev⟩, hle⟩
    refine ⟨fun s => w (Strand.over s), ⟨fun s => hpos _, fun s => ?_⟩, fun s => ?_⟩
    · show w (Strand.over (g.strandRev s)) = w (Strand.over s)
      rw [over_strandRev, hrev]
    · rw [hst, stretch_split, ← stretch_eq_sum]
      exact hle _

/-- **The growth is kept.** -/
theorem growth_eq_of_word_eq : g'.growth = g.growth := by
  unfold growth
  simp only [growthLE_iff_of_word_eq hw]

/-- **Irreducibility is kept.** -/
theorem isIrreducible_of_word_eq (hg : g.IsIrreducible) : g'.IsIrreducible := by
  intro A ⟨s₀, hs₀⟩ hτ hA
  have hmem : ∀ s ∈ A, ∀ i, (⟨Strand.over s, i⟩ : g.Strands) ∈ A := fun s hs i => by
    refine hA s hs _ ?_
    rw [hw]
    exact g.mem_split_word ⟨Strand.over s, i⟩
  have hB : {d : G.Dart | ∀ i, (⟨d, i⟩ : g.Strands) ∈ A} = Set.univ := by
    refine hg _ ⟨Strand.over s₀, hmem s₀ hs₀⟩ (fun d hd i => ?_) (fun d hd e he => ?_)
    · have hl := g.length_word_reverse d
      have h := hτ _ (hd ⟨(g.word d).length - 1 - i, by have := i.2; omega⟩)
      convert h using 1
      exact strand_ext rfl (by
        show (i : ℕ) = (g.word d).length - 1 - ((g.word d).length - 1 - i)
        have := i.2
        omega)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
      exact hmem _ (hd ⟨j, hj⟩)
  refine Set.eq_univ_of_forall fun s => ?_
  have h : s.1 ∈ {d : G.Dart | ∀ i, (⟨d, i⟩ : g.Strands) ∈ A} := hB ▸ Set.mem_univ s.1
  exact h s.2

end SelfMap

variable (g : FatMap G H)

/-- The strand of the map dart to dart above a strand. -/
def liftUnit (s : g.Strands) : g.unit.Strands :=
  ⟨s, ⟨0, (g.length_unit_word s).symm ▸ Nat.one_pos⟩⟩

/-- Every strand of the map dart to dart is such a lift. -/
theorem liftUnit_fst (x : g.unit.Strands) : g.liftUnit x.1 = x :=
  strand_ext rfl (g.unit_snd x).symm

/-- The lift keeps being marked. -/
theorem isMarked_liftUnit (s : g.Strands) :
    Strand.IsMarked (g.liftUnit s) ↔ Strand.IsMarked s :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The lift keeps the vertices. -/
theorem sameVertex_liftUnit (s t : g.Strands) :
    Strand.SameVertex (g.liftUnit s) (g.liftUnit t) ↔ Strand.SameVertex s t :=
  (g.unit_sameVertex _ _).trans (g.subdivision_sameVertex s t)

/-- The lift keeps the darts under the strands. -/
theorem over_liftUnit (s : g.Strands) : Strand.over (g.liftUnit s) = Strand.over s :=
  g.over_unit _

/-- The strands of the map dart to dart are lifts. -/
theorem liftUnit_surjective : Function.Surjective g.liftUnit :=
  fun x => ⟨x.1, g.liftUnit_fst x⟩

/-- **Tightness is kept.** -/
theorem isTight_unit_iff : g.unit.IsTight ↔ g.IsTight := by
  unfold IsTight
  rw [g.liftUnit_surjective.forall]
  simp only [g.liftUnit_surjective.exists, isMarked_liftUnit, sameVertex_liftUnit,
    over_liftUnit, unit_lt_iff]
  rfl

/-- The letters of the composite before a strand of the subdivision. -/
theorem offset_unit_split {d : G.Dart} {i : ℕ} (h : i ≤ (g.word d).length) :
    g.unit.offset g.split d i = i := by
  show (((g.splitWord d).take i).flatMap g.unitWord).length = i
  unfold unitWord
  rw [← List.map_eq_flatMap, List.length_map, List.length_take, length_splitWord]
  omega

/-- **A fat map is the composite of the subdivision and the map dart to dart.** -/
theorem unit_comp_split : g.unit.comp g.split = g := by
  refine FatMap.ext (funext g.over_first)
    (funext g.flatMap_split_word) fun s t s' t' h₁ h₂ h₃ h₄ => ?_
  have key : ∀ (s : g.unit.CompStrand g.split) (s' : g.Strands), s.1 = s'.1 → (s.2 : ℕ) = s'.2 →
      g.unit.inner g.split s = g.liftUnit s' := by
    intro s s' h₁ h₂
    refine (g.unit.outer_inner_eq g.split (a := ⟨s'.1, ⟨s'.2, ?_⟩⟩) (b := g.liftUnit s') ?_ h₁
      ?_).2
    · show _ < (g.splitWord s'.1).length
      rw [length_splitWord]
      exact s'.2.isLt
    · refine Eq.trans ?_ (g.over_split ⟨s'.1, ⟨s'.2, ?_⟩⟩).symm
      exacts [rfl, by rw [length_splitWord]; exact s'.2.isLt]
    · show (s.2 : ℕ) = g.unit.offset g.split s'.1 s'.2 + 0
      rw [g.offset_unit_split s'.2.isLt.le, h₂, Nat.add_zero]
  refine (comp_lt_iff _ _).trans ?_
  rw [key s s' h₁ h₂, key t t' h₃ h₄]
  exact ⟨fun h => h.elim id fun h => h.2.elim, Or.inl⟩

/-- The word of the map read on the subdivision. -/
theorem split_comp_unit_word (g : FatMap G G) (s : g.Strands) :
    (g.split.comp g.unit).word s = g.split.word (Strand.over s) :=
  List.flatMap_singleton _ _

/-- **The map read on the subdivision has the same growth.** -/
theorem growth_split_comp_unit (g : FatMap G G) : (g.split.comp g.unit).growth = g.growth :=
  growth_eq_of_word_eq g.split_comp_unit_word

/-- **The map read on the subdivision is irreducible with the map.** -/
theorem isIrreducible_split_comp_unit {g : FatMap G G} (hg : g.IsIrreducible) :
    (g.split.comp g.unit).IsIrreducible :=
  isIrreducible_of_word_eq g.split_comp_unit_word hg

end FatMap

end FatGraph

end Surface

end
