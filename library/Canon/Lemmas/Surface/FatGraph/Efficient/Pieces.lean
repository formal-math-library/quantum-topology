/-
The chord ends of the subdivided source over one dart of the target.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Weights

/-!
# Pieces

A chord end at a dart of the source becomes one at the first strand of the dart, and a turn inside
an image becomes the chord of an inner vertex of the subdivided source.  These pieces are carried
to chord ends by the map of the subdivision which sends each strand to one dart.

* `Surface.FatGraph.FatMap.pieces`: the chord ends of the subdivision over given ones.
* `Surface.FatGraph.FatMap.unit_endImage_first`, `Surface.FatGraph.FatMap.unit_endImage_inner`:
  their images.
* `Surface.FatGraph.FatMap.IsLegal.isNoncrossing_takenEnds`: the turns of all images do not cross.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

variable (g : FatMap G H)

/-! ### The vertices of the subdivision -/

theorem valence_first (a : G.Dart) : g.subdivision.valence (g.first a) = G.valence a :=
  g.steps_first a a

theorem keyBound_first (a : G.Dart) : g.subdivision.keyBound (g.first a) = G.keyBound a := by
  simp only [keyBound, g.valence_first, g.first_mem_marked_iff]

theorem mateDart_first (a : G.Dart) (r : ℕ) :
    g.subdivision.mateDart (g.first a, r) = g.first (G.mateDart (a, r)) := by
  simp only [mateDart, g.valence_first, g.first_mem_marked_iff, g.σ_pow_first]

theorem mate_first (a : G.Dart) (r : ℕ) :
    g.subdivision.mate (g.first a, r) =
      (g.first (G.mate (a, r)).1, (G.mate (a, r)).2) :=
  Prod.ext (g.mateDart_first a r) (by simp only [mate_snd, g.keyBound_first])

variable {g} {s : g.Strands}

theorem valence_inner (h : (s.2 : ℕ) ≠ 0) : g.subdivision.valence s = 2 := by
  have h₂ : (g.subdivision.σ ^ 2) s = s := by
    rw [pow_two, Equiv.Perm.mul_apply]
    exact g.σ_σ_of_ne_zero h
  refine le_antisymm (steps_le two_pos h₂) ?_
  by_contra hlt
  have h₁ := σ_pow_valence (G := g.subdivision) s
  have := valence_pos (G := g.subdivision) s
  rw [show g.subdivision.valence s = 1 by change ¬ 2 ≤ g.subdivision.valence s at hlt; omega,
    pow_one] at h₁
  exact (g.nextStrand_spec h).2.1 h₁.symm

theorem notMem_marked_inner (h : (s.2 : ℕ) ≠ 0) : s ∉ g.subdivision.marked :=
  g.notMem_marked_of_ne_zero h

theorem keyBound_inner (h : (s.2 : ℕ) ≠ 0) : g.subdivision.keyBound s = 2 := by
  rw [keyBound_of_notMem (notMem_marked_inner h), valence_inner h]

theorem mate_inner (h : (s.2 : ℕ) ≠ 0) :
    g.subdivision.mate (s, 1) = (g.nextStrand s, 1) := by
  refine Prod.ext ?_ (by simp only [mate_snd, keyBound_inner h])
  rw [mate_fst, mateDart_of_le (by rw [valence_inner h]; omega), pow_one]

/-! ### The map dart to dart -/

variable (g)

theorem over_unit_first (s : g.Strands) : (g.unit.first s).over = s.over :=
  g.over_unit _

theorem unit_first_fst (u : g.unit.Strands) : g.unit.first u.1 = u :=
  (g.unit.eq_first (g.unit_snd u)).symm

theorem unit_lt_first (s t : g.Strands) :
    g.unit.lt (g.unit.first s) (g.unit.first t) ↔ g.lt s t :=
  g.unit_lt_iff _ _

theorem unit_arcLen (s t : g.Strands) :
    g.unit.arcLen (g.unit.first s) (g.unit.first t) = g.arcLen s t := by
  simp only [arcLen, g.over_unit_first, g.unit_lt_first]

theorem unit_isFree (s t : g.Strands) :
    g.unit.IsFree (g.unit.first s) (g.unit.first t) ↔ g.IsFree s t := by
  have hlt : g.unit.lt = fun u v => g.lt u.1 v.1 :=
    funext fun u => funext fun v => propext (g.unit_lt_iff u v)
  have hb : ∀ u : g.Strands,
      CycBtw g.unit.lt (g.unit.first s) (g.unit.first u) (g.unit.first t) ↔ CycBtw g.lt s u t :=
    fun u => by rw [hlt]; exact g.unit_cycBtw _ _ _
  refine ⟨fun h u hu hc => ?_, fun h u hu hc => ?_⟩
  · exact h (g.unit.first u) ⟨rfl, hu⟩ ((hb u).2 hc)
  · rw [← g.unit_first_fst u] at hc
    exact h u.1 hu.2 ((hb u.1).1 hc)

theorem unit_turnKey (s t : g.Strands) :
    g.unit.turnKey (g.unit.first s) (g.unit.first t) = g.turnKey s t := by
  simp only [turnKey, g.unit_arcLen, g.unit_isFree, g.over_unit_first]

theorem unit_endImage_first (a : G.Dart) (r : ℕ) :
    g.unit.endImage (g.first a, r) = g.endImage (a, r) := by
  refine Prod.ext (g.over_unit_first _) ?_
  simp only [endImage, imageKey, g.mateDart_first, g.first_mem_marked_iff, g.valence_first,
    g.unit_turnKey, g.unit_arcLen, g.over_unit_first]

theorem unit_endImage_inner {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) :
    g.unit.endImage (s, 1) = (s.over, g.turnKey s (g.nextStrand s)) := by
  refine Prod.ext (g.over_unit_first _) ?_
  have hm : g.subdivision.mateDart (s, 1) = g.nextStrand s := congrArg Prod.fst (mate_inner h)
  show g.unit.imageKey (s, 1) = _
  rw [imageKey_of_notMem _ (notMem_marked_inner h), hm, g.unit_turnKey]

/-- The chord ends of the subdivision over given chord ends and the turns inside the images. -/
def pieces (E : Set (G.Dart × ℕ)) : Set (g.Strands × ℕ) :=
  {p | ((p.1.2 : ℕ) = 0 ∧ (p.1.1, p.2) ∈ E) ∨ ((p.1.2 : ℕ) ≠ 0 ∧ p.2 = 1)}

variable {g} {E : Set (G.Dart × ℕ)}

theorem first_mem_pieces {a : G.Dart} {r : ℕ} : (g.first a, r) ∈ g.pieces E ↔ (a, r) ∈ E :=
  ⟨fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => Or.inl ⟨rfl, h⟩⟩

theorem inner_mem_pieces (h : (s.2 : ℕ) ≠ 0) : (s, 1) ∈ g.pieces E :=
  Or.inr ⟨h, rfl⟩

/-- Pieces come from chord ends of the source or from turns inside images. -/
theorem pieces_cases {p : g.Strands × ℕ} (hp : p ∈ g.pieces E) :
    (∃ a r, (a, r) ∈ E ∧ p = (g.first a, r)) ∨ ((p.1.2 : ℕ) ≠ 0 ∧ p = (p.1, 1)) := by
  rcases hp with ⟨h, hE⟩ | ⟨h, h1⟩
  · exact Or.inl ⟨_, _, hE, by rw [← g.eq_first h]⟩
  · exact Or.inr ⟨h, by rw [← h1]⟩

theorem isChordEnd_pieces (hE : ∀ e ∈ E, G.IsChordEnd e) :
    ∀ p ∈ g.pieces E, g.subdivision.IsChordEnd p := by
  intro p hp
  rcases pieces_cases hp with ⟨a, r, h, rfl⟩ | ⟨h, hp⟩
  · exact ⟨(hE _ h).1, by rw [g.keyBound_first]; exact (hE _ h).2⟩
  · rw [hp]
    exact ⟨one_pos, by rw [keyBound_inner h]; exact one_lt_two⟩

theorem mate_mem_pieces (hE : ∀ e ∈ E, G.mate e ∈ E) :
    ∀ p ∈ g.pieces E, g.subdivision.mate p ∈ g.pieces E := by
  intro p hp
  rcases pieces_cases hp with ⟨a, r, h, rfl⟩ | ⟨h, hp⟩
  · rw [g.mate_first]
    exact first_mem_pieces.2 (hE _ h)
  · rw [hp, mate_inner h]
    exact inner_mem_pieces (g.nextStrand_spec h).2.2.1

theorem isNoncrossing_pieces (hE : G.IsNoncrossing E) (hEc : ∀ e ∈ E, G.IsChordEnd e) :
    g.subdivision.IsNoncrossing (g.pieces E) := by
  intro t r i q hr hq hrN hqN hi hir
  rcases pieces_cases hr with ⟨a, r', ha, h⟩ | ⟨h, hp⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [g.σ_pow_first, first_mem_pieces] at hq
    rw [g.valence_first] at hrN hqN ⊢
    rw [g.first_mem_marked_iff]
    exact hE a r i q ha hq hrN hqN hi hir
  · obtain ⟨-, rfl⟩ := Prod.mk.inj hp
    omega

end FatMap

/-- The turns of the images of a legal map and their images do not cross. -/
theorem FatMap.IsLegal.isNoncrossing_takenEnds {g : FatMap G G} (hg : g.IsLegal) :
    G.IsNoncrossing g.takenEnds := by
  let T : ℕ → Set (G.Dart × ℕ) := fun n =>
    {e | ∃ s : g.Strands, (s.2 : ℕ) ≠ 0 ∧ ∃ k < n, g.endImage^[k] (g.turnEnd s) = e}
  suffices h : ∀ n, G.IsNoncrossing (T n) by
    intro a r i q ha hq
    obtain ⟨s, hs, k, hk⟩ := ha
    obtain ⟨s', hs', k', hk'⟩ := hq
    exact h (k + k' + 1) a r i q ⟨s, hs, k, by omega, hk⟩ ⟨s', hs', k', by omega, hk'⟩
  intro n
  induction n with
  | zero => exact fun a r i q ha => absurd ha fun ⟨_, _, k, hk, _⟩ => k.not_lt_zero hk
  | succ n ih =>
    have hc : ∀ e ∈ T n, G.IsChordEnd e := fun e ⟨s, hs, k, _, hk⟩ =>
      hk ▸ (hg.iterate_turnEnd hs k).1
    refine (g.unit.isNoncrossing_endImage (FatMap.isNoncrossing_pieces ih hc)
      (FatMap.isChordEnd_pieces hc)).mono ?_
    rintro e ⟨s, hs, k, hk, rfl⟩
    cases k with
    | zero =>
      refine ⟨(s, 1), ⟨FatMap.inner_mem_pieces hs, ?_⟩, g.unit_endImage_inner hs⟩
      show (g.unit.endImage (s, 1)).2 ≠ 0
      rw [g.unit_endImage_inner hs]
      exact hg s hs 0
    | succ k =>
      rw [Function.iterate_succ_apply']
      refine ⟨(g.first _, _), ⟨FatMap.first_mem_pieces.2 ⟨s, hs, k, by omega, rfl⟩, ?_⟩,
        g.unit_endImage_first _ _⟩
      show (g.unit.endImage (g.first _, _)).2 ≠ 0
      rw [g.unit_endImage_first, ← Function.iterate_succ_apply' g.endImage k]
      exact hg s hs (k + 1)

end FatGraph

end Surface

end
