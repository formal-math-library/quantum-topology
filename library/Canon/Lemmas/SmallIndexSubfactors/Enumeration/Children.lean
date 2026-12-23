import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step
import Mathlib.Data.List.ProdSigma

/-!
# The children of a level of a pair of principal graphs

The two generating steps as programs on the rows of the top level, with a further test `Q` as
filter, and their completeness: at an odd depth pairs of rows, one for each graph; at an even
depth units of the duality of one graph.

## Main results

* `SmallIndexSubfactors.Enumeration.exists_mem_pairedChildren`: the step at an odd depth.
* `SmallIndexSubfactors.Enumeration.exists_mem_orbitChildren`: the step at an even depth.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

variable {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d d' : ℝ} {k n : ℕ}

/-- For each row of a level, the sum of its squares: what the level below uses at that vertex. -/
def rowsSquares (rows : List (List ℕ)) : List ℕ :=
  rows.map fun r => (r.map fun a => a * a).sum

/-- The test on part of a new odd depth: the column bound in both graphs and `Q`. -/
noncomputable def pairedTest (k : ℕ) (Q : List (List ℕ × List ℕ) → Bool)
    (rows rows' : List (List ℕ)) (l : List (List ℕ × List ℕ)) : Bool :=
  columnsWithin k (rowsSquares rows) (l.map Prod.fst) &&
    (columnsWithin k (rowsSquares rows') (l.map Prod.snd) && Q l)

/-- The test on part of a new even depth of one graph: the column bound and `Q`. -/
noncomputable def orbitTest (k : ℕ) (Q : List (List ℕ ⊕ List ℕ × List ℕ) → Bool)
    (rows : List (List ℕ)) (l : List (List ℕ ⊕ List ℕ × List ℕ)) : Bool :=
  columnsWithin k (rowsSquares rows) (l.flatMap unitRows) && Q l

/-- The children at an odd depth: lists of pairs of candidate rows, each pair passing the test by
itself, that stay within the column bound in both graphs and pass `Q`. -/
noncomputable def pairedChildren (k : ℕ) (Q : List (List ℕ × List ℕ) → Bool)
    (rows rows' : List (List ℕ)) :
    List (List (List ℕ × List ℕ)) :=
  multisets (pairedTest k Q rows rows') (k * rows.length)
    ((candidateRows k rows.length ×ˢ candidateRows k rows'.length).filter
      fun b => pairedTest k Q rows rows' [b]) []

/-- The children of one graph at an even depth: lists of units within the column bound that pass
`Q`. -/
noncomputable def orbitChildren (k : ℕ) (Q : List (List ℕ ⊕ List ℕ × List ℕ) → Bool)
    (rows : List (List ℕ)) :
    List (List (List ℕ ⊕ List ℕ × List ℕ)) :=
  multisets (orbitTest k Q rows) (k * rows.length)
    ((orbitCandidates (candidateRows k rows.length)).filter fun b => orbitTest k Q rows [b]) []

/-- The sums of squares of the rows of an enumerated level. -/
theorem rowsSquares_levelRow (G : WGraph V) (below prev : List V) :
    rowsSquares (prev.map (levelRow G below)) =
      prev.map fun p => ((levelRow G below p).map fun a => a * a).sum :=
  List.map_map

/-- **The step at an odd depth.** If the test holds on every selection of distinct vertices, in
any order, the next level of two graphs matched by `τ` is one of the children. -/
theorem exists_mem_pairedChildren (hG : G.IsGraded d) (hG' : G'.IsGraded d')
    (hk : d ^ 2 < k + 1) (hk' : d' ^ 2 < k + 1) {prev below : List V} {prev' below' : List V'}
    (hprev : IsLevelList G n prev) (hprev' : IsLevelList G' n prev')
    (hbelow : below.Nodup) (hbelow' : below'.Nodup)
    (hdepth : ∀ u ∈ below, G.depth u + 1 = n) (hdepth' : ∀ u ∈ below', G'.depth u + 1 = n)
    (τ : {v // G.depth v = n + 1} ≃ {v // G'.depth v = n + 1})
    {Q : List (List ℕ × List ℕ) → Bool}
    (hQ : ∀ ws : List {v // G.depth v = n + 1}, ws.Nodup → ∀ l : List (List ℕ × List ℕ),
      l.Perm (ws.map fun v => (levelRow G prev v.1, levelRow G' prev' (τ v).1)) → Q l = true) :
    ∃ ws : List {v // G.depth v = n + 1},
      IsLevelList G (n + 1) (ws.map Subtype.val) ∧
      IsLevelList G' (n + 1) (ws.map fun v => (τ v).1) ∧
        (ws.map fun v => (levelRow G prev v.1, levelRow G' prev' (τ v).1)) ∈
          pairedChildren k Q (prev.map (levelRow G below)) (prev'.map (levelRow G' below')) := by
  let rows := prev.map (levelRow G below)
  let rows' := prev'.map (levelRow G' below')
  have key : ∀ ws : List {v // G.depth v = n + 1}, ws.Nodup → ∀ l : List (List ℕ × List ℕ),
      l.Perm (ws.map fun v => (levelRow G prev v.1, levelRow G' prev' (τ v).1)) →
        pairedTest k Q rows rows' l = true := by
    intro ws hws l hl
    rw [pairedTest, Bool.and_eq_true, Bool.and_eq_true, columnsWithin_perm _ _ (hl.map Prod.fst),
      columnsWithin_perm _ _ (hl.map Prod.snd), List.map_map, List.map_map,
      rowsSquares_levelRow, rowsSquares_levelRow]
    refine ⟨?_, ?_, hQ ws hws l hl⟩
    · have := columnsWithin_levelRow hG hk hprev hbelow hdepth
        (hws.map Subtype.val_injective) fun w hw => by
          obtain ⟨⟨w', hw'⟩, -, rfl⟩ := List.mem_map.1 hw
          exact hw'
      rwa [List.map_map] at this
    · have := columnsWithin_levelRow hG' hk' hprev' hbelow' hdepth'
        (ws := ws.map fun v => (τ v).1)
        (hws.map (Subtype.val_injective.comp τ.injective)) fun w hw => by
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
          exact (τ v).2
      rwa [List.map_map] at this
  obtain ⟨next, next', hnext, hnext', ws, rfl, rfl, hmem⟩ :=
    exists_pairedLevel_mem_multisets hG hG' hk hk' hprev hprev' τ
      (cands := candidateRows k prev.length ×ˢ candidateRows k prev'.length)
      (fun r hr r' hr' _ => List.mem_product.2 ⟨hr, hr'⟩) key
  refine ⟨ws, hnext, hnext', ?_⟩
  rw [List.map_map, List.map_map, List.zip_map'] at hmem
  have hmem' := mem_multisets_filter (fun b => pairedTest k Q rows rows' [b]) hmem fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact key [v] (List.nodup_singleton v) _ (List.Perm.refl _)
  rw [pairedChildren, List.length_map, List.length_map]
  exact hmem'

/-- **The step at an even depth.** If the test holds on every selection of distinct orbits, in
any order, the next level of a graph with an involution is one of the children, written out
orbit by orbit. -/
theorem exists_mem_orbitChildren (hG : G.IsGraded d) (hk : d ^ 2 < k + 1) {prev below : List V}
    (hprev : IsLevelList G n prev) (hbelow : below.Nodup)
    (hdepth : ∀ u ∈ below, G.depth u + 1 = n) [DecidableEq {v // G.depth v = n + 1}]
    {σ : {v // G.depth v = n + 1} → {v // G.depth v = n + 1}} (hσ : ∀ v, σ (σ v) = v)
    {Q : List (List ℕ ⊕ List ℕ × List ℕ) → Bool}
    (hQ : ∀ os : List {v // G.depth v = n + 1}, (os.flatMap (orbitList σ)).Nodup → ∀ l,
      l.Perm (os.map (orbitUnit σ fun v => levelRow G prev v.1)) → Q l = true) :
    ∃ os : List {v // G.depth v = n + 1},
      IsLevelList G (n + 1) ((os.flatMap (orbitList σ)).map Subtype.val) ∧
        os.map (orbitUnit σ fun v => levelRow G prev v.1) ∈
          orbitChildren k Q (prev.map (levelRow G below)) := by
  let rows := prev.map (levelRow G below)
  have key : ∀ os : List {v // G.depth v = n + 1}, (os.flatMap (orbitList σ)).Nodup → ∀ l,
      l.Perm (os.map (orbitUnit σ fun v => levelRow G prev v.1)) →
        orbitTest k Q rows l = true := by
    intro os hnd l hl
    rw [orbitTest, Bool.and_eq_true, columnsWithin_perm _ _ (hl.flatMap_right unitRows),
      flatMap_unitRows_map_orbitUnit, rowsSquares_levelRow]
    refine ⟨?_, hQ os hnd l hl⟩
    have := columnsWithin_levelRow hG hk hprev hbelow hdepth (hnd.map Subtype.val_injective)
      fun w hw => by
        obtain ⟨⟨w', hw'⟩, -, rfl⟩ := List.mem_map.1 hw
        exact hw'
    rwa [List.map_map] at this
  obtain ⟨os, hos, hmem⟩ := exists_orbitLevel_mem_multisets hG hk hprev hσ key
  refine ⟨os, hos, ?_⟩
  have hmem' := mem_multisets_filter (fun b => orbitTest k Q rows [b]) hmem fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    refine key [v] ?_ _ (List.Perm.refl _)
    rw [List.flatMap_singleton]
    exact (List.nodup_flatMap.1 (List.Nodup.of_map _ hos.1)).1 v hv
  rw [orbitChildren, List.length_map]
  exact hmem'

end SmallIndexSubfactors.Enumeration
