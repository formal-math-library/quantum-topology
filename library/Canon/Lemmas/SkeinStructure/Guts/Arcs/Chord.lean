/-
Cutting blocks along a chord and gluing two blocks along a pair.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic

/-!
# Blocks cut along a chord

A model of a disc cut along a chord is a family of maps of the discs of the finer blocks into
those of the coarser ones, injective but for the chord, which are glued along one pair of arcs.
Given such a model, the finer blocks determine the coarser ones and, once the arcs are lifted,
the coarser ones determine the finer ones.

## Main definitions

* `SkeinStructure.Guts.ChordModel`: the maps of the discs.
* `SkeinStructure.Guts.Blocks.Refines`: the blocks correspond through a model.

## Main results

* `SkeinStructure.Guts.Blocks.exists_coarse`: two blocks glued along a pair.
* `SkeinStructure.Guts.Blocks.exists_fine`: a block cut along a chord.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Turning twice is turning by the exclusive or. -/
theorem turnHeight_comp (f g : Bool) (s : I) :
    turnHeight f (turnHeight g s) = turnHeight (f ^^ g) s := by
  cases f <;> cases g <;> simp [turnHeight]

/-- The orientation rule after turning the two sides. -/
theorem orient_turn {p q : Prop} {a b c : Bool} (h : p ↔ (q ↔ b = true)) :
    (p ↔ a = false) ↔ ((q ↔ c = false) ↔ (a ^^ (b ^^ c)) = true) := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢ <;> tauto

/-- Maps of discs cut along a chord, whose two sides are the arcs from `f o` to `l o`. -/
structure ChordModel {b : ℕ} (side : Bool → Fin (b + 1)) (f l : Bool → ℝ) where
  /-- The coarse block over a fine one. -/
  index : Fin (b + 1) → Fin b
  /-- The map of the disc of a fine block. -/
  map : Fin (b + 1) → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)
  /-- Whether the height is turned. -/
  turn : Fin (b + 1) → Bool
  ne : side false ≠ side true
  surjective (r' : Fin b) (w : closedBall (0 : ℂ) 1) : ∃ r z, index r = r' ∧ map r z = w
  index_side : index (side false) = index (side true)
  map_chord (t : I) : map (side false) (rimArc (f false) (l false) t) =
    map (side true) (rimArc (f true) (l true) t)
  eq_of_map_eq (r r' : Fin (b + 1)) (z z' : closedBall (0 : ℂ) 1) :
    index r = index r' → map r z = map r' z' → (r = r' ∧ z = z') ∨
      ∃ o t, r = side o ∧ z = rimArc (f o) (l o) t ∧
        r' = side (!o) ∧ z' = rimArc (f !o) (l !o) t
  norm_map (r : Fin (b + 1)) (z : closedBall (0 : ℂ) 1) : ‖(map r z : ℂ)‖ = 1 ↔
    ‖(z : ℂ)‖ = 1 ∧ ∀ o t, r = side o → rimArc (f o) (l o) t = z → t = 0 ∨ t = 1
  arcImage (r : Fin (b + 1)) (a a' : ℝ) : a ≠ a' → |a' - a| < 2 * π →
    (∀ o, r = side o → Disjoint (range (rimArc a a')) (range (rimArc (f o) (l o)))) →
    ∃ c c', c ≠ c' ∧ |c' - c| < 2 * π ∧ (∀ t, rimArc c c' t = map r (rimArc a a' t)) ∧
      (c < c' ↔ (a < a' ↔ turn r = false))

/-- The two sides of the chord go to one block. -/
theorem ChordModel.index_side_eq {b : ℕ} {side : Bool → Fin (b + 1)} {f l : Bool → ℝ}
    (M : ChordModel side f l) (o : Bool) : M.index (side o) = M.index (side !o) := by
  cases o
  · exact M.index_side
  · exact M.index_side.symm

/-- The two sides of the chord go to the same points. -/
theorem ChordModel.map_chord_eq {b : ℕ} {side : Bool → Fin (b + 1)} {f l : Bool → ℝ}
    (M : ChordModel side f l) (o : Bool) (t : I) :
    M.map (side o) (rimArc (f o) (l o) t) = M.map (side !o) (rimArc (f !o) (l !o) t) := by
  cases o
  · exact M.map_chord t
  · exact (M.map_chord t).symm

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- An end of an arc is marked exactly when that of the other arc is. -/
theorem marked_of_marked_otherArc (B : Blocks P W b k) {j : Fin k × Bool} {t : I}
    (ht : t = 0 ∨ t = 1) (h : B.arc j t ∈ B.marked (B.owner j)) :
    B.arc (otherArc j) t ∈ B.marked (B.owner (otherArc j)) := by
  by_contra hm
  refine B.notMem_interior _ _ (B.norm_arc _ t) (fun i hi u hu => ?_) hm
    (turnHeight (B.flip j.1) 0) ?_
  · obtain ⟨-, rfl⟩ := B.arc_eq_arc hi hu
    exact ht
  · rw [← B.block_arc]
    exact (B.marked_mem _ _ h 0).1

variable {side : Bool → Fin (b + 1)} {f l : Bool → ℝ}

/-- The blocks `F` are the blocks `C` cut along the pair `e` by the model `M`. -/
structure Refines (C : Blocks P W b k) (F : Blocks P W (b + 1) (k + 1)) (e : Fin (k + 1))
    (M : ChordModel side f l) : Prop where
  owner_chord (o : Bool) : F.owner (e, o) = side o
  arc_chord (o : Bool) (t : I) : F.arc (e, o) t = rimArc (f o) (l o) t
  owner_succAbove (i : Fin k) (o : Bool) :
    C.owner (i, o) = M.index (F.owner (e.succAbove i, o))
  arc_succAbove (i : Fin k) (o : Bool) (t : I) :
    C.arc (i, o) t = M.map (F.owner (e.succAbove i, o)) (F.arc (e.succAbove i, o) t)
  block_eq (r : Fin (b + 1)) (z : closedBall (0 : ℂ) 1) (s : I) :
    C.block (M.index r) (M.map r z, turnHeight (M.turn r) s) = F.block r (z, s)
  marked_iff (r : Fin (b + 1)) (z : closedBall (0 : ℂ) 1) :
    z ∈ F.marked r ↔ M.map r z ∈ C.marked (M.index r)

/-- The other rectangles are unchanged. -/
theorem Refines.rectangle_eq {C : Blocks P W b k} {F : Blocks P W (b + 1) (k + 1)}
    {e : Fin (k + 1)} {M : ChordModel side f l} (h : Refines C F e M) (i : Fin k) :
    C.rectangle i = F.rectangle (e.succAbove i) := by
  ext x
  rw [C.mem_rectangle_iff false, F.mem_rectangle_iff false]
  simp only [h.owner_succAbove, h.arc_succAbove]
  refine exists_congr fun t => ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨turnHeight (M.turn (F.owner (e.succAbove i, false))) s,
      by rw [← h.block_eq, turnHeight_turnHeight]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, h.block_eq _ _ s⟩

/-- **Two blocks glued along a pair.** -/
theorem exists_coarse (F : Blocks P W (b + 1) (k + 1)) (e : Fin (k + 1))
    (M : ChordModel (fun o => F.owner (e, o)) (fun o => F.first (e, o)) fun o => F.last (e, o))
    (hflip : F.flip e = (M.turn (F.owner (e, false)) ^^ M.turn (F.owner (e, true)))) :
    ∃ C : Blocks P W b k, Refines C F e M := by
  classical
  have hflip' : ∀ o, F.flip e = (M.turn (F.owner (e, o)) ^^ M.turn (F.owner (e, !o))) := by
    intro o
    cases o
    · exact hflip
    · rw [hflip, Bool.xor_comm]; rfl
  -- equal images have equal values
  have hcompat : ∀ r r' z z' s s', M.index r = M.index r' → M.map r z = M.map r' z' →
      turnHeight (M.turn r) s = turnHeight (M.turn r') s' →
      F.block r (z, s) = F.block r' (z', s') := by
    intro r r' z z' s s' hi hm hs
    rcases M.eq_of_map_eq r r' z z' hi hm with ⟨rfl, rfl⟩ | ⟨o, t, rfl, rfl, rfl, rfl⟩
    · rw [← turnHeight_turnHeight (M.turn r) s, hs, turnHeight_turnHeight]
    · refine (F.block_arc (e, o) t s).trans ?_
      refine congrArg (fun u : I => F.block (F.owner (e, !o)) (F.arc (e, !o) t, u)) ?_
      show turnHeight (F.flip e) s = s'
      rw [hflip' o, Bool.xor_comm, ← turnHeight_comp, hs, turnHeight_turnHeight]
  choose ρ ζ hρ hζ using M.surjective
  let value : Fin b → closedBall (0 : ℂ) 1 × I → X := fun r' p =>
    F.block (ρ r' p.1) (ζ r' p.1, turnHeight (M.turn (ρ r' p.1)) p.2)
  have hvalue : ∀ r z s,
      value (M.index r) (M.map r z, turnHeight (M.turn r) s) = F.block r (z, s) := fun r z s =>
    hcompat _ _ _ _ _ _ (hρ _ _) (hζ _ _) (by simp)
  have hcont : ∀ r', Continuous (value r') := by
    intro r'
    let π' : (Σ _ : {r // M.index r = r'}, closedBall (0 : ℂ) 1 × I) →
        closedBall (0 : ℂ) 1 × I := fun q =>
      (M.map q.1 q.2.1, turnHeight (M.turn q.1) q.2.2)
    have hπ : Continuous π' := by
      refine continuous_sigma fun r => ?_
      show Continuous fun a : closedBall (0 : ℂ) 1 × I =>
        (M.map r.1 a.1, turnHeight (M.turn r.1) a.2)
      exact ((M.map r.1).continuous.comp continuous_fst).prodMk
        ((continuous_turnHeight _).comp continuous_snd)
    have hπs : Function.Surjective π' := fun p =>
      ⟨⟨⟨ρ r' p.1, hρ r' p.1⟩, ζ r' p.1, turnHeight (M.turn (ρ r' p.1)) p.2⟩,
        Prod.ext (hζ r' p.1) (by simp [π'])⟩
    rw [(hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff]
    refine continuous_sigma fun r => ?_
    obtain ⟨r, rfl⟩ := r
    exact (F.block r).continuous.congr fun q => (hvalue r q.1 q.2).symm
  -- the arcs
  have harc : ∀ j : Fin k × Bool, ∃ c c', c ≠ c' ∧ |c' - c| < 2 * π ∧
      (∀ t, rimArc c c' t =
        M.map (F.owner (e.succAbove j.1, j.2)) (F.arc (e.succAbove j.1, j.2) t)) ∧
      (c < c' ↔ (F.first (e.succAbove j.1, j.2) < F.last (e.succAbove j.1, j.2) ↔
        M.turn (F.owner (e.succAbove j.1, j.2)) = false)) := fun j =>
    M.arcImage _ _ _ (F.first_ne_last _) (F.abs_sub_lt _) fun o ho =>
      F.disjoint_arcs (fun h => Fin.succAbove_ne e j.1 (congrArg Prod.fst h)) ho
  choose c c' hc hc2 hct hco using harc
  have hoff : ∀ (i : Fin k) (o o' : Bool) (t t' : I),
      F.owner (e.succAbove i, o) = F.owner (e, o') →
      F.arc (e.succAbove i, o) t ≠ rimArc (F.first (e, o')) (F.last (e, o')) t' :=
    fun i o o' t t' ho h => Fin.succAbove_ne e i (congrArg Prod.fst (F.arc_eq_arc ho h).1)
  have hrim : ∀ r, ∀ z ∈ F.marked r, ‖(M.map r z : ℂ)‖ = 1 := fun r z hz =>
    (M.norm_map r z).2 ⟨(F.marked_subset r hz).1, fun o t ho ht =>
      (F.marked_subset r hz).2 (e, o) ho.symm t ht⟩
  let owner' : Fin k × Bool → Fin b := fun j => M.index (F.owner (e.succAbove j.1, j.2))
  let flip' : Fin k → Bool := fun i => (M.turn (F.owner (e.succAbove i, false)) ^^
    (F.flip (e.succAbove i) ^^ M.turn (F.owner (e.succAbove i, true))))
  let marked' : Fin b → Set (closedBall (0 : ℂ) 1) := fun r' =>
    ⋃ r ∈ {r | M.index r = r'}, M.map r '' F.marked r
  have h_orient : ∀ i,
      c (i, false) < c' (i, false) ↔ (c (i, true) < c' (i, true) ↔ flip' i = true) := by
    intro i
    rw [hco, hco]
    exact orient_turn (F.orient _)
  have h_disjoint_arcs : Pairwise fun j j' => owner' j = owner' j' →
      Disjoint (range (rimArc (c j) (c' j))) (range (rimArc (c j') (c' j'))) := by
    intro j j' hne ho
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    rw [hct, hct] at h
    rcases M.eq_of_map_eq _ _ _ _ ho.symm h with ⟨h1, h2⟩ | ⟨o, u, h1, h2, -⟩
    · refine hne (Prod.ext (Fin.succAbove_right_injective
        (congrArg Prod.fst (F.arc_eq_arc h1 h2).1).symm) ?_)
      exact (congrArg Prod.snd (F.arc_eq_arc h1 h2).1).symm
    · exact hoff _ _ o _ u h1 h2
  have h_glue : ∀ (j : Fin k × Bool) (t s : I), value (owner' j) (rimArc (c j) (c' j) t, s) =
      value (owner' (otherArc j))
        (rimArc (c (otherArc j)) (c' (otherArc j)) t, turnHeight (flip' j.1) s) := by
    rintro ⟨i, o⟩ t s
    show value _ (rimArc _ _ t, s) = value _ (rimArc _ _ t, _)
    rw [hct, hct]
    obtain ⟨s, rfl⟩ : ∃ u, turnHeight (M.turn (F.owner (e.succAbove i, o))) u = s :=
      ⟨_, turnHeight_turnHeight _ s⟩
    rw [hvalue, F.block_arc]
    refine (hvalue _ _ _).symm.trans ?_
    show value _ (_, _) = value _ (_, turnHeight _ (turnHeight _ s))
    simp only [otherArc, turnHeight_comp]
    congr 3
    cases o <;> simp only [flip', Bool.not_false, Bool.not_true] <;>
      cases M.turn (F.owner (e.succAbove i, false)) <;>
      cases M.turn (F.owner (e.succAbove i, true)) <;> cases F.flip (e.succAbove i) <;> rfl
  have h_eq_of_block_eq : ∀ (r' r'' : Fin b) (p p' : closedBall (0 : ℂ) 1 × I), value r' p = value r'' p' →
      (r' = r'' ∧ p = p') ∨ ∃ j t, r' = owner' j ∧ p.1 = rimArc (c j) (c' j) t ∧
        r'' = owner' (otherArc j) ∧ p'.1 = rimArc (c (otherArc j)) (c' (otherArc j)) t ∧
        p'.2 = turnHeight (flip' j.1) p.2 := by
    intro r' r'' p p' h
    obtain ⟨r, z, hr, hz⟩ := M.surjective r' p.1
    obtain ⟨r₂, z₂, hr₂, hz₂⟩ := M.surjective r'' p'.1
    obtain ⟨s, hs⟩ : ∃ u, turnHeight (M.turn r) u = p.2 := ⟨_, turnHeight_turnHeight _ _⟩
    obtain ⟨s₂, hs₂⟩ : ∃ u, turnHeight (M.turn r₂) u = p'.2 := ⟨_, turnHeight_turnHeight _ _⟩
    obtain ⟨w, v⟩ := p
    obtain ⟨w', v'⟩ := p'
    subst hr hr₂ hz hz₂ hs hs₂
    rw [hvalue, hvalue] at h
    rcases F.eq_of_block_eq r r₂ _ _ h with ⟨rfl, h2⟩ | ⟨j, t, hj, hj1, hj', hj2, hj3⟩
    · cases h2; exact Or.inl ⟨rfl, rfl⟩
    · simp only at hj1 hj2 hj3
      obtain ⟨i, o⟩ := j
      rcases Fin.eq_self_or_eq_succAbove e i with rfl | ⟨i, rfl⟩
      · left
        have hi : M.index r = M.index r₂ := by
          rw [hj, hj']; exact M.index_side_eq o
        refine ⟨hi, Prod.ext ?_ ?_⟩
        · show M.map r z = M.map r₂ z₂
          rw [hj1, hj2, hj, hj']
          exact M.map_chord_eq o t
        · show turnHeight (M.turn r) s = turnHeight (M.turn r₂) s₂
          rw [hj3, turnHeight_comp, hj, hj', hflip' o]
          simp only [otherArc]
          cases M.turn (F.owner (i, o)) <;> cases M.turn (F.owner (i, !o)) <;> rfl
      · right
        refine ⟨(i, o), t, by rw [hj], ?_, by rw [hj']; rfl, ?_, ?_⟩
        · show M.map r z = rimArc _ _ t
          rw [hct, hj1, hj]
          rfl
        · show M.map r₂ z₂ = rimArc _ _ t
          rw [hct, hj2, hj']
          rfl
        · show turnHeight (M.turn r₂) s₂ = turnHeight _ (turnHeight (M.turn r) s)
          rw [hj3, hj, hj', turnHeight_comp, turnHeight_comp]
          congr 1
          cases o <;> simp only [flip', otherArc, Bool.not_false, Bool.not_true] <;>
          cases M.turn (F.owner (e.succAbove i, false)) <;>
          cases M.turn (F.owner (e.succAbove i, true)) <;> cases F.flip (e.succAbove i) <;> rfl
  have h_iUnion_range : ⋃ r', range (value r') = W := by
    refine Eq.trans ?_ F.iUnion_range
    ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨r', p, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨r, ⟨z, s⟩, rfl⟩
      exact ⟨_, _, hvalue r z s⟩
  have h_marked_subset : ∀ r', marked' r' ⊆ {z | ‖(z : ℂ)‖ = 1 ∧
      ∀ j, owner' j = r' → ∀ t : I, rimArc (c j) (c' j) t = z → t = 0 ∨ t = 1} := by
    intro r' w hw
    simp only [marked', mem_iUnion, mem_ofPred_eq] at hw
    obtain ⟨r, rfl, z, hz, rfl⟩ := hw
    refine ⟨hrim r z hz, fun j hj t ht => ?_⟩
    rw [hct] at ht
    rcases M.eq_of_map_eq _ _ _ _ hj ht with ⟨h1, h2⟩ | ⟨o, u, h1, h2, -⟩
    · exact (F.marked_subset r hz).2 _ h1 t h2
    · exact absurd h2 (hoff _ _ o _ u h1)
  have h_mem_interior : ∀ (r' : Fin b) (w : closedBall (0 : ℂ) 1) (s : I), (‖(w : ℂ)‖ < 1 ∨
      ∃ j t, owner' j = r' ∧ t ≠ 0 ∧ t ≠ 1 ∧ rimArc (c j) (c' j) t = w) →
      value r' (w, s) ∈ interior W := by
    intro r' w s hw
    obtain ⟨r, z, rfl, rfl⟩ := M.surjective r' w
    obtain ⟨s, rfl⟩ : ∃ u, turnHeight (M.turn r) u = s := ⟨_, turnHeight_turnHeight _ _⟩
    rw [hvalue]
    refine F.mem_interior r z s ?_
    rcases hw with hw | ⟨j, t, hj, h0, h1, hjt⟩
    · by_cases hz : ‖(z : ℂ)‖ = 1
      · right
        have : ¬∀ o u, r = F.owner (e, o) →
          rimArc (F.first (e, o)) (F.last (e, o)) u = z → u = 0 ∨ u = 1 :=
        fun h => (ne_of_lt hw) ((M.norm_map r z).2 ⟨hz, h⟩)
        simp only [not_forall, not_or, exists_prop] at this
        obtain ⟨o, u, ho, hu, hu0, hu1⟩ := this
        exact ⟨(e, o), u, ho.symm, hu0, hu1, hu⟩
      · exact Or.inl (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hz)
    · rw [hct] at hjt
      rcases M.eq_of_map_eq _ _ _ _ hj hjt with ⟨g1, g2⟩ | ⟨o, u, g1, g2, -⟩
      · exact Or.inr ⟨_, t, g1, h0, h1, g2⟩
      · exact absurd g2 (hoff _ _ o _ u g1)
  have h_marked_mem : ∀ (r' : Fin b) (w : closedBall (0 : ℂ) 1), w ∈ marked' r' → ∀ s : I,
      value r' (w, s) ∈ interior W ∩ TopManifold.boundary 3 X := by
    intro r' w hw s
    simp only [marked', mem_iUnion, mem_ofPred_eq] at hw
    obtain ⟨r, rfl, z, hz, rfl⟩ := hw
    obtain ⟨s, rfl⟩ : ∃ u, turnHeight (M.turn r) u = s := ⟨_, turnHeight_turnHeight _ _⟩
    rw [hvalue]
    exact F.marked_mem r z hz s
  have h_notMem_interior : ∀ (r' : Fin b) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 →
      (∀ j, owner' j = r' → ∀ t : I, rimArc (c j) (c' j) t = w → t = 0 ∨ t = 1) →
      w ∉ marked' r' → ∀ s : I, value r' (w, s) ∉ interior W := by
    intro r' w hw harc hm s
    obtain ⟨r, z, rfl, rfl⟩ := M.surjective r' w
    obtain ⟨s, rfl⟩ : ∃ u, turnHeight (M.turn r) u = s := ⟨_, turnHeight_turnHeight _ _⟩
    rw [hvalue]
    obtain ⟨hz, hch⟩ := (M.norm_map r z).1 hw
    refine F.notMem_interior r z hz (fun j hj t ht => ?_) (fun hz' => hm ?_) s
    · obtain ⟨i, o⟩ := j
      rcases Fin.eq_self_or_eq_succAbove e i with rfl | ⟨i, rfl⟩
      · exact hch o t hj.symm ht
      · refine harc (i, o) (congrArg M.index hj) t ?_
        rw [hct, ← hj, ← ht]
        rfl
    · simp only [marked', mem_iUnion, mem_ofPred_eq]
      exact ⟨r, rfl, z, hz', rfl⟩
  let C : Blocks P W b k :=
    { block := fun r' => ⟨value r', hcont r'⟩
      owner := owner'
      first := c
      last := c'
      flip := flip'
      first_ne_last := hc
      abs_sub_lt := hc2
      orient := h_orient
      disjoint_arcs := h_disjoint_arcs
      glue := h_glue
      eq_of_block_eq := h_eq_of_block_eq
      iUnion_range := h_iUnion_range
      mem_iff := fun r' p => (F.mem_iff _ _).trans turnHeight_end_iff
      marked := marked'
      marked_subset := h_marked_subset
      isClosed_marked := fun r' => (toFinite _).isClosed_biUnion fun r _ =>
        ((F.isClosed_marked r).isCompact.image (M.map r).continuous).isClosed
      mem_interior := h_mem_interior
      marked_mem := h_marked_mem
      notMem_interior := h_notMem_interior }
  refine ⟨C, fun o => rfl, fun o t => rfl, fun i o => rfl, fun i o t => hct (i, o) t, hvalue,
    fun r z => ?_⟩
  show _ ↔ M.map r z ∈ ⋃ r'' ∈ {r'' | M.index r'' = M.index r}, M.map r'' '' F.marked r''
  simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun h => ⟨r, rfl, z, h, rfl⟩, fun ⟨r'', hr, z'', hz'', he⟩ => ?_⟩
  rcases M.eq_of_map_eq _ _ _ _ hr he with ⟨rfl, rfl⟩ | ⟨o, t, rfl, rfl, rfl, rfl⟩
  · exact hz''
  · exact F.marked_of_marked_otherArc (j := (e, o))
      ((F.marked_subset _ hz'').2 (e, o) rfl t rfl) hz''

/-- **A block cut along a chord.** -/
theorem exists_fine (C : Blocks P W b k) (M : ChordModel side f l)
    (hfl : ∀ o, f o ≠ l o ∧ |l o - f o| < 2 * π)
    (horient : f false < l false ↔
      (f true < l true ↔ (M.turn (side false) ^^ M.turn (side true)) = true))
    (hlift : ∀ j, ∃ r a a', M.index r = C.owner j ∧ a ≠ a' ∧ |a' - a| < 2 * π ∧
      (∀ t, M.map r (rimArc a a' t) = C.arc j t) ∧
      (a < a' ↔ (C.first j < C.last j ↔ M.turn r = false)) ∧
      ∀ o, r = side o → Disjoint (range (rimArc a a')) (range (rimArc (f o) (l o)))) :
    ∃ F : Blocks P W (b + 1) (k + 1), Refines C F (Fin.last k) M := by
  classical
  choose r a a' hr ha ha2 hat hao hoff using hlift
  let owner' : Fin (k + 1) × Bool → Fin (b + 1) := fun j =>
    Fin.lastCases (side j.2) (fun i => r (i, j.2)) j.1
  let first' : Fin (k + 1) × Bool → ℝ := fun j =>
    Fin.lastCases (f j.2) (fun i => a (i, j.2)) j.1
  let last' : Fin (k + 1) × Bool → ℝ := fun j =>
    Fin.lastCases (l j.2) (fun i => a' (i, j.2)) j.1
  let flip' : Fin (k + 1) → Bool := fun e =>
    Fin.lastCases (M.turn (side false) ^^ M.turn (side true))
      (fun i => M.turn (r (i, false)) ^^ (C.flip i ^^ M.turn (r (i, true)))) e
  let value : Fin (b + 1) → closedBall (0 : ℂ) 1 × I → X := fun r' p =>
    C.block (M.index r') (M.map r' p.1, turnHeight (M.turn r') p.2)
  have hcont : ∀ r', Continuous (value r') := fun r' =>
    (C.block _).continuous.comp (((M.map r').continuous.comp continuous_fst).prodMk
      ((continuous_turnHeight _).comp continuous_snd))
  have hchord : ∀ o r'' z t, r'' = side o → z = rimArc (f o) (l o) t →
      ∀ j u, r j = r'' → rimArc (a j) (a' j) u ≠ z := by
    intro o r'' z t hr'' hz j u hj hu
    exact disjoint_left.1 (hoff j o (hj.trans hr'')) ⟨u, hu⟩ ⟨t, hz.symm⟩
  have h_orient : ∀ e, first' (e, false) < last' (e, false) ↔
      (first' (e, true) < last' (e, true) ↔ flip' e = true) := by
    intro e
    induction e using Fin.lastCases with
    | last => simpa [first', last', flip'] using horient
    | cast i =>
      simp only [first', last', flip', Fin.lastCases_castSucc]
      rw [hao, hao]
      exact orient_turn (C.orient i)
  have h_disjoint_arcs : Pairwise fun j j' => owner' j = owner' j' →
      Disjoint (range (rimArc (first' j) (last' j))) (range (rimArc (first' j') (last' j'))) := by
    rintro ⟨e, o⟩ ⟨e', o'⟩ hne ho
    induction e using Fin.lastCases with
    | last =>
      induction e' using Fin.lastCases with
      | last =>
        simp only [owner', Fin.lastCases_last] at ho
        refine absurd ?_ hne
        cases o <;> cases o' <;>
          first | rfl | exact absurd ho M.ne | exact absurd ho.symm M.ne
      | cast i =>
        simp only [owner', first', last', Fin.lastCases_last, Fin.lastCases_castSucc] at ho ⊢
        exact (hoff _ o ho.symm).symm
    | cast i =>
      induction e' using Fin.lastCases with
      | last =>
        simp only [owner', first', last', Fin.lastCases_last, Fin.lastCases_castSucc] at ho ⊢
        exact hoff _ o' ho
      | cast i' =>
        simp only [owner', first', last', Fin.lastCases_castSucc] at ho ⊢
        have hij : (i, o) ≠ (i', o') := fun h => hne <| Prod.ext
          (congrArg Fin.castSucc (congrArg Prod.fst h)) (congrArg Prod.snd h :)
        rw [disjoint_left]
        rintro _ ⟨t, rfl⟩ ⟨t', h⟩
        refine hij (C.arc_eq_arc (t := t) (t' := t') ?_ ?_).1
        · rw [← hr, ← hr, ho]
        · rw [← hat, ← hat, ← ho, h]
  have h_glue : ∀ (j : Fin (k + 1) × Bool) (t s : I),
      value (owner' j) (rimArc (first' j) (last' j) t, s) = value (owner' (otherArc j))
        (rimArc (first' (otherArc j)) (last' (otherArc j)) t, turnHeight (flip' j.1) s) := by
    rintro ⟨e, o⟩ t s
    induction e using Fin.lastCases with
    | last =>
      simp only [value, owner', first', last', flip', otherArc, Fin.lastCases_last,
        turnHeight_comp]
      rw [M.map_chord_eq o t]
      cases o <;>
        simp only [Bool.not_false, Bool.not_true, M.index_side] <;>
        cases M.turn (side false) <;> cases M.turn (side true) <;> rfl
    | cast i =>
      simp only [value, owner', first', last', flip', otherArc, Fin.lastCases_castSucc,
        turnHeight_comp, hr, hat]
      rw [C.block_arc]
      simp only [otherArc, turnHeight_comp]
      congr 3
      cases o <;> simp only [Bool.not_false, Bool.not_true] <;>
        cases M.turn (r (i, false)) <;> cases M.turn (r (i, true)) <;> cases C.flip i <;> rfl
  have h_eq_of_block_eq : ∀ (r' r'' : Fin (b + 1)) (p p' : closedBall (0 : ℂ) 1 × I),
      value r' p = value r'' p' → (r' = r'' ∧ p = p') ∨ ∃ j t, r' = owner' j ∧
        p.1 = rimArc (first' j) (last' j) t ∧ r'' = owner' (otherArc j) ∧
        p'.1 = rimArc (first' (otherArc j)) (last' (otherArc j)) t ∧
        p'.2 = turnHeight (flip' j.1) p.2 := by
    rintro r' r'' ⟨z, s⟩ ⟨z', s'⟩ h
    rcases C.eq_of_block_eq _ _ _ _ h with ⟨hi, hp⟩ | ⟨⟨i, o⟩, t, h1, h2, h3, h4, h5⟩
    · obtain ⟨hm, hs⟩ := Prod.ext_iff.1 hp
      simp only at hm hs
      rcases M.eq_of_map_eq _ _ _ _ hi hm with ⟨rfl, rfl⟩ | ⟨o, t, rfl, rfl, rfl, rfl⟩
      · left
        refine ⟨rfl, Prod.ext rfl ?_⟩
        rw [← turnHeight_turnHeight (M.turn r') s, hs, turnHeight_turnHeight]
      · refine Or.inr ⟨(Fin.last k, o), t, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [owner', first', last', flip', otherArc, Fin.lastCases_last]
        rw [← turnHeight_turnHeight (M.turn (side !o)) s', ← hs, turnHeight_comp]
        cases h0 : M.turn (side false) <;> cases h1 : M.turn (side true) <;> cases o <;>
          simp [h0, h1]
    · simp only at h2 h4 h5
      change _ = C.arc (i, o) t at h2
      change _ = C.arc (otherArc (i, o)) t at h4
      rw [← hat] at h2 h4
      rw [← hr] at h1 h3
      rcases M.eq_of_map_eq _ _ _ _ h1 h2 with ⟨rfl, rfl⟩ | ⟨o', u, -, -, g1, g2⟩
      rotate_left
      · exact absurd g2 (hchord _ _ _ u g1 rfl _ t rfl)
      rcases M.eq_of_map_eq _ _ _ _ h3 h4 with ⟨rfl, rfl⟩ | ⟨o', u, -, -, g1, g2⟩
      rotate_left
      · exact absurd g2 (hchord _ _ _ u g1 rfl _ t rfl)
      refine Or.inr ⟨(i.castSucc, o), t, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [owner', first', last', flip', otherArc, Fin.lastCases_castSucc]
      rw [← turnHeight_turnHeight (M.turn (r (i, !o))) s']
      simp only [otherArc] at h5
      rw [h5, turnHeight_comp, turnHeight_comp]
      congr 1
      cases o <;> simp only [Bool.not_false, Bool.not_true] <;>
        cases M.turn (r (i, false)) <;> cases M.turn (r (i, true)) <;> cases C.flip i <;> rfl
  have h_iUnion_range : ⋃ r', range (value r') = W := by
    refine Eq.trans ?_ C.iUnion_range
    ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨r', p, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨r', ⟨w, v⟩, rfl⟩
      obtain ⟨r'', z, rfl, rfl⟩ := M.surjective r' w
      exact ⟨r'', (z, turnHeight (M.turn r'') v), by simp [value]⟩
  let marked' : Fin (b + 1) → Set (closedBall (0 : ℂ) 1) := fun r' =>
    M.map r' ⁻¹' C.marked (M.index r')
  have h_marked_subset : ∀ r', marked' r' ⊆ {z | ‖(z : ℂ)‖ = 1 ∧
      ∀ j, owner' j = r' → ∀ t : I, rimArc (first' j) (last' j) t = z → t = 0 ∨ t = 1} := by
    intro r' z hz
    obtain ⟨hn, hfree⟩ := C.marked_subset _ hz
    obtain ⟨hn', hch⟩ := (M.norm_map r' z).1 hn
    refine ⟨hn', ?_⟩
    rintro ⟨e, o⟩ ho t ht
    induction e using Fin.lastCases with
    | last =>
      simp only [owner', first', last', Fin.lastCases_last] at ho ht
      exact hch o t ho.symm ht
    | cast i =>
      simp only [owner', first', last', Fin.lastCases_castSucc] at ho ht
      exact hfree (i, o) (by rw [← hr, ho]) t ((hat _ t).symm.trans (by rw [ho, ht]))
  have h_mem_interior : ∀ (r' : Fin (b + 1)) (z : closedBall (0 : ℂ) 1) (s : I),
      (‖(z : ℂ)‖ < 1 ∨ ∃ j t, owner' j = r' ∧ t ≠ 0 ∧ t ≠ 1 ∧
        rimArc (first' j) (last' j) t = z) → value r' (z, s) ∈ interior W := by
    intro r' z s hz
    refine C.mem_interior _ _ _ ?_
    have hinner : ¬(‖(z : ℂ)‖ = 1 ∧ ∀ o t, r' = side o → rimArc (f o) (l o) t = z →
        t = 0 ∨ t = 1) → ‖(M.map r' z : ℂ)‖ < 1 := fun h =>
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 (M.map r' z).2) (mt (M.norm_map r' z).1 h)
    rcases hz with hz | ⟨⟨e, o⟩, t, ho, h0, h1, ht⟩
    · exact Or.inl (hinner fun h => (ne_of_lt hz) h.1)
    · induction e using Fin.lastCases with
      | last =>
        simp only [owner', first', last', Fin.lastCases_last] at ho ht
        exact Or.inl (hinner fun h => (h.2 o t ho.symm ht).elim h0 h1)
      | cast i =>
        simp only [owner', first', last', Fin.lastCases_castSucc] at ho ht
        exact Or.inr ⟨(i, o), t, by rw [← hr, ho], h0, h1,
          (hat _ t).symm.trans (by rw [ho, ht])⟩
  have h_notMem_interior : ∀ (r' : Fin (b + 1)) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ j, owner' j = r' → ∀ t : I, rimArc (first' j) (last' j) t = z → t = 0 ∨ t = 1) →
      z ∉ marked' r' → ∀ s : I, value r' (z, s) ∉ interior W := by
    intro r' z hz harc hm s
    refine C.notMem_interior _ _ ((M.norm_map r' z).2 ⟨hz, fun o t ho ht => ?_⟩) ?_ hm _
    · refine harc (Fin.last k, o) ?_ t ?_ <;>
        simp only [owner', first', last', Fin.lastCases_last]
      exacts [ho.symm, ht]
    · rintro ⟨i, o⟩ hj t ht
      change C.arc (i, o) t = M.map r' z at ht
      rw [← hat] at ht
      rw [← hr] at hj
      rcases M.eq_of_map_eq _ _ _ _ hj ht with ⟨g1, g2⟩ | ⟨o', u, g1, g2, -⟩
      · refine harc (i.castSucc, o) ?_ t ?_ <;>
          simp only [owner', first', last', Fin.lastCases_castSucc]
        exacts [g1, g2]
      · exact absurd g2 (hchord _ _ _ u g1 rfl _ t rfl)
  let F : Blocks P W (b + 1) (k + 1) :=
    { block := fun r' => ⟨value r', hcont r'⟩
      owner := owner'
      first := first'
      last := last'
      flip := flip'
      first_ne_last := fun ⟨e, o⟩ => by
        induction e using Fin.lastCases with
        | last => simpa [first', last'] using (hfl o).1
        | cast i => simpa [first', last'] using ha (i, o)
      abs_sub_lt := fun ⟨e, o⟩ => by
        induction e using Fin.lastCases with
        | last => simpa [first', last'] using (hfl o).2
        | cast i => simpa [first', last'] using ha2 (i, o)
      orient := h_orient
      disjoint_arcs := h_disjoint_arcs
      glue := h_glue
      eq_of_block_eq := h_eq_of_block_eq
      iUnion_range := h_iUnion_range
      mem_iff := fun r' p => (C.mem_iff _ _).trans turnHeight_end_iff
      marked := marked'
      marked_subset := h_marked_subset
      isClosed_marked := fun r' => (C.isClosed_marked _).preimage (M.map r').continuous
      mem_interior := h_mem_interior
      marked_mem := fun r' z hz s => C.marked_mem _ _ hz _
      notMem_interior := h_notMem_interior }
  refine ⟨F, ⟨fun o => ?_, fun o t => ?_, fun i o => ?_, fun i o t => ?_, fun _ _ _ => rfl,
    fun _ _ => Iff.rfl⟩⟩
  · simp [F, owner']
  · simp [F, Blocks.arc, first', last']
  · simp [F, owner', hr]
  · simp [F, Blocks.arc, first', last', owner', hat]

end Blocks

end SkeinStructure.Guts

end
