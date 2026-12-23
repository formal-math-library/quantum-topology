import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Straighten
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BottomTangleColours

/-!
# Serpentine bottom tangles

The component `i` of a serpentine bottom tangle runs up and down `k i + 1` times. Minima inside
its block join the neighbouring places `2j + 1`, `2j + 2`, a pure braid follows, and maxima join
the places `2j`, `2j + 1`. For each colour of the components there is the coloured word.

## Main definitions

* `Canon.SlicedTangle.serpentineLine`: the line under the braid.
* `Canon.SlicedTangle.serpentineCups`, `Canon.SlicedTangle.serpentineCaps`: the minima inside the
  blocks and the maxima.
* `Canon.BottomTangleDiagram.serpentine`: the bottom tangle of a pure braid word.

## Main results

* `Canon.SlicedTangle.serpentineCaps_unit`: the maxima are those over side by side pairs.
* `Canon.BottomTangleDiagram.slices_serpentine`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

open BottomTangleDiagram (pairColours bottomEnds)
open CodeValue (Word)

universe u

variable {κ : Type u} {κ' : Type u}

/-- The `m` pairs of ends of one colour, each pointing down and up. -/
abbrev blockEnds (a : κ) (m : ℕ) : List (TangleEnd κ) :=
  BottomTangleDiagram.pairEnds fun _ : Fin m => a

/-- The minima inside one block: `k` pairs pointing up and down, put behind the first end. -/
def blockCups (a : κ) : ℕ → List (Slice κ (NoCoupon κ))
  | 0 => []
  | k + 1 => blockCups a k ++ [⟨[(a, false)], .cup (a, true), (a, true) :: blockEnds a k⟩]

/-- The maxima over the pairs of one block, from the right. -/
def blockCaps (a : κ) : ℕ → List (Slice κ (NoCoupon κ))
  | 0 => []
  | m + 1 => (blockCaps a m).map (Slice.whisker · [(a, false), (a, true)] []) ++
      [⟨[], .cap (a, false), []⟩]

/-- The line under the braid of a serpentine bottom tangle: `k i + 1` pairs of the colour `c i`
for each component. -/
def serpentineLine : ∀ {n : ℕ}, (Fin n → κ) → (Fin n → ℕ) → List (TangleEnd κ)
  | 0, _, _ => []
  | _ + 1, c, k =>
      blockEnds (c 0) (k 0 + 1) ++ serpentineLine (fun i => c i.succ) fun i => k i.succ

/-- The minima inside the blocks of a serpentine bottom tangle. -/
def serpentineCups : ∀ {n : ℕ}, (Fin n → κ) → (Fin n → ℕ) → List (Slice κ (NoCoupon κ))
  | 0, _, _ => []
  | _ + 1, c, k => (blockCups (c 0) (k 0)).map
        (Slice.whisker · [] (BottomTangleDiagram.pairEnds fun i => c i.succ)) ++
      (serpentineCups (fun i => c i.succ) fun i => k i.succ).map
        (Slice.whisker · (blockEnds (c 0) (k 0 + 1)) [])

/-- The maxima of a serpentine bottom tangle. -/
def serpentineCaps : ∀ {n : ℕ}, (Fin n → κ) → (Fin n → ℕ) → List (Slice κ (NoCoupon κ))
  | 0, _, _ => []
  | _ + 1, c, k => (serpentineCaps (fun i => c i.succ) fun i => k i.succ).map
        (Slice.whisker · (blockEnds (c 0) (k 0 + 1)) []) ++ blockCaps (c 0) (k 0 + 1)

theorem isPath_blockCups (a : κ) : ∀ k : ℕ,
    IsPath (blockEnds a 1) (blockCups a k) (blockEnds a (k + 1))
  | 0 => rfl
  | k + 1 => (isPath_blockCups a k).append (by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip, blockEnds,
        BottomTangleDiagram.pairEnds])

theorem isPath_blockCaps (a : κ) : ∀ m : ℕ, IsPath (blockEnds a m) (blockCaps a m) []
  | 0 => rfl
  | m + 1 => by
    refine IsPath.append (t := [(a, false), (a, true)]) ?_ ?_
    · simpa [blockEnds, BottomTangleDiagram.pairEnds] using
        (isPath_blockCaps a m).whisker [(a, false), (a, true)] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

theorem isPath_serpentineCups : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    IsPath (BottomTangleDiagram.pairEnds c) (serpentineCups c k) (serpentineLine c k)
  | 0, _, _ => rfl
  | _ + 1, c, k => by
    refine IsPath.append ?_ ?_
      (t := blockEnds (c 0) (k 0 + 1) ++ BottomTangleDiagram.pairEnds fun i => c i.succ)
    · exact (isPath_blockCups (c 0) (k 0)).whisker [] (BottomTangleDiagram.pairEnds fun i => c i.succ)
    · simpa [serpentineLine] using (isPath_serpentineCups (fun i => c i.succ) fun i => k i.succ).whisker
        (blockEnds (c 0) (k 0 + 1)) []

theorem isPath_serpentineCaps : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    IsPath (serpentineLine c k) (serpentineCaps c k) []
  | 0, _, _ => rfl
  | _ + 1, c, k => by
    refine IsPath.append (t := blockEnds (c 0) (k 0 + 1)) ?_ (isPath_blockCaps _ _)
    simpa [serpentineLine] using (isPath_serpentineCaps (fun i => c i.succ) fun i => k i.succ).whisker
      (blockEnds (c 0) (k 0 + 1)) []

theorem length_blockEnds (a : κ) : ∀ m : ℕ, (blockEnds a m).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    show (blockEnds a m).length + 2 = _
    rw [length_blockEnds a m]
    omega

theorem length_serpentineLine : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    (serpentineLine c k).length = 2 * ∑ i, (k i + 1)
  | 0, _, _ => rfl
  | n + 1, c, k => by
    rw [serpentineLine, List.length_append, length_blockEnds, length_serpentineLine,
      Fin.sum_univ_succ]
    omega

section Colours

variable (g : κ → κ')

theorem map_blockEnds (a : κ) : ∀ m : ℕ,
    (blockEnds a m).map (Prod.map g _root_.id) = blockEnds (g a) m
  | 0 => rfl
  | m + 1 => by
    show _ :: _ :: (blockEnds a m).map (Prod.map g _root_.id) = _
    rw [map_blockEnds a m]
    rfl

theorem map_blockCups (a : κ) : ∀ k : ℕ,
    (blockCups a k).map (Slice.colourStrands g) = blockCups (g a) k
  | 0 => rfl
  | k + 1 => by
    simp only [blockCups, List.map_append, map_blockCups a k, List.map_cons, List.map_nil,
      Slice.colourStrands, Generator.colourStrands, map_blockEnds]
    rfl

theorem map_blockCaps (a : κ) : ∀ m : ℕ,
    (blockCaps a m).map (Slice.colourStrands g) = blockCaps (g a) m
  | 0 => rfl
  | m + 1 => by
    simp [blockCaps, ← map_blockCaps a m, List.map_map, Function.comp_def,
      Slice.colourStrands, Generator.colourStrands, Slice.whisker]

theorem map_pairEndsLine : ∀ {n : ℕ} (c : Fin n → κ),
    (BottomTangleDiagram.pairEnds c).map (Prod.map g _root_.id) =
      BottomTangleDiagram.pairEnds (g ∘ c)
  | 0, _ => rfl
  | _ + 1, c => by
    show _ :: _ :: (BottomTangleDiagram.pairEnds fun i => c i.succ).map (Prod.map g _root_.id) = _
    rw [map_pairEndsLine]
    rfl

theorem fst_pairEnds : ∀ {n : ℕ} (c : Fin n → κ),
    (BottomTangleDiagram.pairEnds c).map Prod.fst = pairColours c
  | 0, _ => rfl
  | _ + 1, c => by
    show _ :: _ :: (BottomTangleDiagram.pairEnds fun i => c i.succ).map Prod.fst = _
    rw [fst_pairEnds]
    rfl

theorem map_serpentineLine : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    (serpentineLine c k).map (Prod.map g _root_.id) = serpentineLine (g ∘ c) k
  | 0, _, _ => rfl
  | _ + 1, c, k => by
    simp [serpentineLine, map_blockEnds, map_serpentineLine, Function.comp_def]

theorem map_serpentineCups : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    (serpentineCups c k).map (Slice.colourStrands g) = serpentineCups (g ∘ c) k
  | 0, _, _ => rfl
  | _ + 1, c, k => by
    rw [serpentineCups, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [show blockCups ((g ∘ c) 0) (k 0) = _ from (map_blockCups g (c 0) (k 0)).symm]
      simp [List.map_map, Function.comp_def, Slice.colourStrands_whisker, map_pairEndsLine]
    · rw [show serpentineCups (fun i => (g ∘ c) i.succ) (fun i => k i.succ) = _ from
        (map_serpentineCups (fun i => c i.succ) fun i => k i.succ).symm]
      simp [List.map_map, Function.comp_def, Slice.colourStrands_whisker, map_pairEndsLine]

theorem map_serpentineCaps : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    (serpentineCaps c k).map (Slice.colourStrands g) = serpentineCaps (g ∘ c) k
  | 0, _, _ => rfl
  | _ + 1, c, k => by
    rw [serpentineCaps, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ (map_blockCaps g _ _)
    rw [show serpentineCaps (fun i => (g ∘ c) i.succ) (fun i => k i.succ) = _ from
      (map_serpentineCaps (fun i => c i.succ) fun i => k i.succ).symm]
    simp [List.map_map, Function.comp_def, Slice.colourStrands_whisker, map_pairEndsLine]

end Colours

section Unit

theorem blockEnds_unit : ∀ m : ℕ, blockEnds () m = bottomEnds m
  | 0 => rfl
  | m + 1 => by
    show _ :: _ :: blockEnds () m = _
    rw [blockEnds_unit m]
    rfl

theorem pairEnds_replicate_upEnd : ∀ m : ℕ,
    pairEnds (List.replicate m upEnd) = bottomEnds m
  | 0 => rfl
  | m + 1 => by
    show _ :: _ :: pairEnds (List.replicate m upEnd) = _
    rw [pairEnds_replicate_upEnd m]
    rfl

theorem blockCaps_unit : ∀ m : ℕ, blockCaps () m = pairCaps (List.replicate m upEnd)
  | 0 => rfl
  | m + 1 => by
    simp [blockCaps, blockCaps_unit m, List.replicate_succ, pairCaps, TangleEnd.flip]

/-- Without colours the line is pairs side by side. -/
theorem serpentineLine_unit : ∀ {n : ℕ} (k : Fin n → ℕ),
    serpentineLine (fun _ => ()) k = bottomEnds (∑ i, (k i + 1))
  | 0, _ => rfl
  | _ + 1, k => by
    rw [serpentineLine, blockEnds_unit, serpentineLine_unit fun i => k i.succ, Fin.sum_univ_succ]
    simp [bottomEnds, List.replicate_add]

/-- Without colours the maxima are those over pairs side by side. -/
theorem serpentineCaps_unit : ∀ {n : ℕ} (k : Fin n → ℕ),
    serpentineCaps (fun _ => ()) k = pairCaps (List.replicate (∑ i, (k i + 1)) upEnd)
  | 0, _ => rfl
  | _ + 1, k => by
    rw [serpentineCaps, blockEnds_unit, serpentineCaps_unit fun i => k i.succ, blockCaps_unit,
      Fin.sum_univ_succ, List.replicate_add (m := k 0 + 1), pairCaps_append, pairEnds_replicate_upEnd]

theorem pairEnds_unit : ∀ n : ℕ,
    BottomTangleDiagram.pairEnds (fun _ : Fin n => ()) = bottomEnds n := blockEnds_unit

end Unit

/-! ### Colours carried through braids and serpentines -/

theorem traces_crossingAt {α : Type*} : ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool)
    {S T C : List α}, Traces (crossingAt (Coupon := NoCoupon κ) s i o) S T C →
      S.length = s.length → T = swapAt S i ∧ C = []
  | [], i, o, S, T, C, h, hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    cases i <;> simp_all [crossingAt, Traces, swapAt]
  | [_], 0, o, S, T, C, h, hS => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hS
    simp_all [crossingAt, Traces, swapAt]
  | a :: b :: r, 0, o, S, T, C, h, hS => by
    obtain ⟨x, y, S, rfl⟩ : ∃ x y S', S = x :: y :: S' := by
      match S, hS with
      | x :: y :: S', _ => exact ⟨x, y, S', rfl⟩
    simp [crossingAt, Traces, swapAt] at h ⊢
    exact ⟨h.2.1.symm, h.2.2⟩
  | a :: r, i + 1, o, S, T, C, h, hS => by
    obtain ⟨x, S, rfl⟩ : ∃ x S', S = x :: S' := by
      match S, hS with
      | x :: S', _ => exact ⟨x, S', rfl⟩
    rw [show crossingAt (Coupon := NoCoupon κ) (a :: r) (i + 1) o =
      (crossingAt r i o).map (Slice.whisker · [a] []) by simp [crossingAt]] at h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := [x]) (M := S) (R := [])
      h (by simp) rfl rfl
    obtain ⟨rfl, rfl⟩ := traces_crossingAt r i o hN (by simpa using hS)
    simp [swapAt]

theorem traces_braidSlices {α : Type*} {m : ℕ} (s : List (TangleEnd κ)) :
    ∀ (w : BraidWord m) {S T C : List α}, Traces (braidSlices (Coupon := NoCoupon κ) s w) S T C →
      s.length = m → S.length = m → C = [] ∧ ∀ p : Fin m,
        T[(BraidGroup.toPerm (BraidGroup.ofWord w) p : ℕ)]? = S[(p : ℕ)]?
  | [], S, T, C, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := h
    simp [BraidGroup.ofWord_nil]
  | l :: w, S, T, C, h, hs, hS => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨rfl, hp⟩ := traces_braidSlices s w h₁ hs hS
    have hU : U.length = (braidEnds s w).length :=
      Traces.length_eq (isPath_braidSlices s w) h₁ (hS.trans hs.symm)
    obtain ⟨rfl, rfl⟩ := traces_crossingAt _ _ _ h₂ hU
    refine ⟨rfl, fun p => ?_⟩
    have hl : (l.1 : ℕ) + 1 < m := by omega
    have hc : BraidGroup.toPerm (cond l.2 (BraidGroup.σ l.1) (BraidGroup.σ l.1)⁻¹) =
        Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) := by
      cases l.2 <;> simp
    rw [BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, hc,
      getElem?_swapAt _ _ _ (by rw [hU, length_braidEnds, hs]; exact hl), ← hp]
    congr 1
    simp only [Equiv.swap_apply_def, BraidGroup.left, BraidGroup.right, Fin.ext_iff]
    split_ifs <;> simp_all

/-- A pure braid keeps the colours on its line. -/
theorem traces_braidSlices_pure {α : Type*} {m : ℕ} {s : List (TangleEnd κ)} {w : BraidWord m}
    {S T C : List α} (h : Traces (braidSlices (Coupon := NoCoupon κ) s w) S T C)
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup m) (hs : s.length = m)
    (hS : S.length = m) : T = S ∧ C = [] := by
  obtain ⟨hC, hp⟩ := traces_braidSlices s w h hs hS
  have hT : T.length = m := by
    rw [Traces.length_eq (isPath_braidSlices s w) h (hS.trans hs.symm), length_braidEnds, hs]
  refine ⟨List.ext_getElem? fun q => ?_, hC⟩
  rcases Nat.lt_or_ge q m with hq | hq
  · have := hp ⟨q, hq⟩
    rwa [MonoidHom.mem_ker.1 hw] at this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem traces_blockCaps {α : Type*} (a : κ) : ∀ {m : ℕ} {S T C : List α},
    Traces (blockCaps a m) S T C → S.length = 2 * m →
      T = [] ∧ C = [] ∧ ∃ d : Fin m → α, S = pairColours d
  | 0, S, T, C, h, hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    exact ⟨h.1.symm, h.2, Fin.elim0, rfl⟩
  | m + 1, S, T, C, h, hS => by
    obtain ⟨x, y, S, rfl⟩ : ∃ x y S', S = x :: y :: S' := by
      match S, hS with
      | x :: y :: S', _ => exact ⟨x, y, S', rfl⟩
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := [x, y]) (M := S) (R := [])
      h₁ (by simp) rfl rfl
    obtain ⟨rfl, rfl, d, rfl⟩ := traces_blockCaps a hN (by simp at hS; omega)
    simp [Traces] at h₂
    obtain ⟨hxy, rfl, rfl⟩ := h₂
    exact ⟨rfl, rfl, Fin.cons x d, by simp [pairColours, hxy]⟩

theorem traces_blockCups {α : Type*} (a : κ) : ∀ {k : ℕ} {x y : α} {T C : List α},
    Traces (blockCups a k) [x, y] T C →
      T.length = 2 * (k + 1) ∧ T[0]? = some x ∧ T[2 * k + 1]? = some y ∧
        (∀ j < k, T[2 * j + 1]? = T[2 * j + 2]?) ∧ ∀ z ∈ C, ∃ j < k, T[2 * j + 1]? = some z
  | 0, x, y, T, C, h => by
    obtain ⟨rfl, rfl⟩ := h
    simp
  | k + 1, x, y, T, C, h => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨hl, h0, hy, hj, hC⟩ := traces_blockCups a h₁
    obtain ⟨u, U, rfl⟩ := List.exists_cons_of_ne_nil (l := U) (by rintro rfl; simp at hl)
    simp [Traces] at h₂ h0
    obtain ⟨-, c, rfl, rfl⟩ := h₂
    refine ⟨by simp at hl ⊢; omega, by simp [h0], ?_, fun j hjk => ?_, fun z hz => ?_⟩
    · simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring] using hy
    · rcases j with _ | j
      · simp
      · simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring,
          show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by ring] using hj j (by omega)
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨j', hj', e⟩ := hC z hz
        exact ⟨j' + 1, by omega, by
          simpa [show 2 * (j' + 1) + 1 = (2 * j' + 1) + 1 + 1 by ring] using e⟩
      · exact ⟨0, by omega, by simp_all⟩

/-- The minima and maxima of serpentines give each component one colour. -/
theorem traces_serpentineCups_caps {α : Type*} : ∀ {n : ℕ} {c : Fin n → κ} {k : Fin n → ℕ}
    {S U T C C' : List α}, Traces (serpentineCups c k) S U C →
      Traces (serpentineCaps c k) U T C' → S.length = 2 * n →
      T = [] ∧ C' = [] ∧ ∃ d : Fin n → α, S = pairColours d ∧ ∀ z ∈ C, z ∈ Set.range d
  | 0, c, k, S, U, T, C, C', h, h', hS => by
    obtain rfl := List.length_eq_zero_iff.1 hS
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h'.1.symm, h'.2, Fin.elim0, rfl, by simp⟩
  | n + 1, c, k, S, U, T, C, C', h, h', hS => by
    obtain ⟨x, y, S, rfl⟩ : ∃ x y S', S = x :: y :: S' := by
      match S, hS with
      | x :: y :: S', _ => exact ⟨x, y, S', rfl⟩
    have hS' : S.length = 2 * n := by simp at hS; omega
    have hpe : ∀ {m : ℕ} (d : Fin m → κ), (BottomTangleDiagram.pairEnds d).length = 2 * m := by
      intro m
      induction m with
      | zero => exact fun d => rfl
      | succ m ih => intro d; simp [BottomTangleDiagram.pairEnds, ih]; omega
    obtain ⟨U₁, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := []) (M := [x, y]) (R := S)
      h₁ rfl rfl (by rw [hpe, hS'])
    obtain ⟨hlen, h0, hy, hmid, hC₁⟩ := traces_blockCups (c 0) hN
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := N) (M := S) (R := [])
      h₂ (by simp) (by rw [hlen, length_blockEnds]) rfl
    obtain ⟨V, D₁, D₂, h₃, h₄, rfl⟩ := Traces.exists_of_append h'
    obtain ⟨T', hT', rfl⟩ := Traces.exists_of_whisker (L := N) (M := N') (R := [])
      h₃ (by simp) (by rw [hlen, length_blockEnds]) rfl
    obtain ⟨rfl, rfl, d, rfl, hd⟩ := traces_serpentineCups_caps hN' hT' hS'
    simp only [List.append_nil] at h₄
    obtain ⟨rfl, rfl, e, rfl⟩ := traces_blockCaps (c 0) h₄ hlen
    have hget : ∀ q < 2 * (k 0 + 1), ∀ hq : q / 2 < k 0 + 1,
        (pairColours e)[q]? = some (e ⟨q / 2, hq⟩) := fun q hq hq' => by
      rw [List.getElem?_eq_getElem (by omega), BottomTangleDiagram.getElem_pairColours _ _ _ hq']
    have hconst : ∀ j (hj : j < k 0 + 1), e ⟨j, hj⟩ = x := by
      intro j
      induction j with
      | zero =>
        intro hj
        have := hget 0 (by omega) (by omega)
        rw [h0] at this
        exact (Option.some.inj this).symm
      | succ j ih =>
        intro hj
        have := hmid j (by omega)
        rw [hget _ (by omega) (by omega), hget _ (by omega) (by omega)] at this
        have := Option.some.inj this
        simp only [show (2 * j + 1) / 2 = j by omega, show (2 * j + 2) / 2 = j + 1 by omega,
          ih (by omega)] at this
        exact this.symm
    have hyx : y = x := by
      have := hget (2 * k 0 + 1) (by omega) (by omega)
      rw [hy] at this
      exact (Option.some.inj this).trans (hconst _ _)
    refine ⟨rfl, rfl, Fin.cons x d, by simp [pairColours, hyx], fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨j, hj, e'⟩ := hC₁ z hz
      rw [hget _ (by omega) (by omega)] at e'
      exact ⟨0, by simpa using ((Option.some.inj e').symm.trans (hconst _ _)).symm⟩
    · obtain ⟨i, rfl⟩ := hd z hz
      exact ⟨i.succ, by simp⟩

end SlicedTangle

namespace BottomTangleDiagram

open SlicedTangle

variable {n : ℕ} (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))

/-- The coloured word of the serpentine bottom tangle of a braid word. -/
def serpentineWord {κ : Type} (c : Fin n → κ) : List (Slice κ (NoCoupon κ)) :=
  serpentineCups c k ++ (braidSlices (serpentineLine c k) P ++ serpentineCaps c k)

variable {k P}

theorem isPath_serpentineWord {κ : Type} (c : Fin n → κ)
    (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) :
    IsPath (pairEnds c) (serpentineWord k P c) [] :=
  (isPath_serpentineCups c k).append ((braidEnds_of_pure (length_serpentineLine c k) hP ▸
    isPath_braidSlices (serpentineLine c k) P).append (isPath_serpentineCaps c k))

theorem traces_serpentineWord {κ α : Type} {c : Fin n → κ}
    (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) {S T C : List α}
    (h : Traces (serpentineWord k P c) S T C) (hS : S.length = 2 * n) :
    ∃ d : Fin n → α, S = pairColours d ∧ ∀ z ∈ C, z ∈ Set.range d := by
  obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
  obtain ⟨V, D₁, D₂, h₂', h₃, rfl⟩ := Traces.exists_of_append h₂
  have hn : (pairEnds c).length = S.length := by
    rw [hS, ← List.length_map (Prod.map (fun _ => ()) _root_.id), map_pairEndsLine]
    rw [show (fun _ => ()) ∘ c = fun _ => () from rfl, pairEnds_unit]
    simp [List.length_flatten]
    omega
  have hU : U.length = 2 * ∑ i, (k i + 1) := by
    rw [Traces.length_eq (isPath_serpentineCups c k) h₁ hn.symm, length_serpentineLine]
  obtain ⟨rfl, rfl⟩ := traces_braidSlices_pure h₂' hP (length_serpentineLine c k) hU
  obtain ⟨-, rfl, d, hd, hC⟩ := traces_serpentineCups_caps h₁ h₃ hS
  exact ⟨d, hd, by simpa using hC⟩

open StrandTrace in
/-- The bottom tangle whose component `i` runs `k i + 1` times up and down through a pure braid,
joined by minima inside the blocks and by the maxima over the pairs side by side. -/
def serpentine (k : Fin n → ℕ) (P : BraidWord (2 * ∑ i, (k i + 1)))
    (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) : BottomTangleDiagram n :=
  let d : SlicedTangle Unit (NoCoupon Unit) (bottomEnds n) [] :=
    ⟨serpentineWord k P fun _ => (), pairEnds_unit n ▸ isPath_serpentineWord (fun _ => ()) hP⟩
  have hlen : (bottomEnds n).length = 2 * n := by simp [List.length_flatten, mul_comm]
  have hpair : (∀ i : Fin n, d.strandTrace.bottom ⟨2 * i.1, by have := i.2; omega⟩ =
      d.strandTrace.bottom ⟨2 * i.1 + 1, by have := i.2; omega⟩) ∧
      Function.Surjective fun i : Fin n =>
        d.strandTrace.bottom ⟨2 * i.1 + 1, by have := i.2; omega⟩ := by
    obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces d.isPath
      (StrandTrace.initial (bottomEnds n)) fun z => z
    have hnil : (List.ofFn fun j => d.strandTrace.top j) = [] := by simp
    rw [show (List.ofFn fun j => ((StrandTrace.initial (bottomEnds n)).addWord d.slices
      d.isPath).top j) = [] from hnil] at hT
    obtain ⟨e, he, hC⟩ := traces_serpentineWord hP hT (by rw [List.length_ofFn, hlen])
    have hf : ∀ (j : ℕ) (hj : j < (bottomEnds n).length),
        d.strandTrace.bottom ⟨j, hj⟩ = e ⟨j / 2, by omega⟩ := fun j hj => by
      have h₁ := hb ⟨j, hj⟩
      have h₂ := List.getElem_of_eq he (i := j) (by rwa [List.length_ofFn])
      rw [List.getElem_ofFn, getElem_pairColours _ _ _ (by omega)] at h₂
      exact h₁.trans h₂
    refine ⟨fun i => ?_, fun z => ?_⟩
    · rw [hf, hf]
      congr 2
      omega
    · obtain ⟨j, hj⟩ | hz := hr z
      · refine ⟨⟨(j : ℕ) / 2, by have : (j : ℕ) < (bottomEnds n).length := j.2; omega⟩, ?_⟩
        have h₂ := List.getElem_of_eq he (i := (j : ℕ))
          (by rw [List.length_ofFn]; exact j.2)
        rw [List.getElem_ofFn, getElem_pairColours _ _ _
          (by have : (j : ℕ) < (bottomEnds n).length := j.2; omega)] at h₂
        show d.strandTrace.bottom _ = z
        rw [hf, ← hj]
        exact (congrArg e (Fin.ext (by simp; omega))).trans h₂.symm
      · obtain ⟨i, hi⟩ := hC z hz
        exact ⟨i, by show d.strandTrace.bottom _ = z; rw [hf, ← hi]; exact congrArg e (Fin.ext (by simp; omega))⟩
  { diagram := d
    component_pair := hpair.1
    bijective_component := by
      refine ⟨fun i i' hii => ?_, hpair.2⟩
      have hp := isPath_serpentineWord (k := k) (_root_.id : Fin n → Fin n) hP
      obtain ⟨C, hC, -⟩ := exists_traces (w := d.slices) hp (by
        simp only [d, serpentineWord, recolour, List.map_append, map_serpentineCups,
          map_serpentineCaps, map_braidSlices, map_serpentineLine, Function.comp_def])
      have hcol : (pairEnds (_root_.id : Fin n → Fin n)).map Prod.fst =
          pairColours (_root_.id : Fin n → Fin n) := fst_pairEnds _
      let g : Fin (initial (bottomEnds n)).numPieces → Fin n := fun z =>
        ⟨z.1 / 2, by have : z.1 < (bottomEnds n).length := z.2; omega⟩
      have hS : (pairColours (_root_.id : Fin n → Fin n)) =
          List.ofFn fun j => g ((initial (bottomEnds n)).top j) := by
        refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj _ => ?_
        rw [getElem_pairColours _ _ _ (by rw [length_pairColours, hlen] at hj; omega),
          List.getElem_ofFn]
        rfl
      rw [hcol, hS] at hC
      obtain ⟨g', -, hb, -, -⟩ :=
        Traces.exists_pieceColours d.isPath (initial (bottomEnds n)) g hC
      have h := (hb _).symm.trans ((congrArg g' hii).trans (hb _))
      have h' := congrArg Fin.val h
      change (2 * (i : ℕ) + 1) / 2 = (2 * (i' : ℕ) + 1) / 2 at h'
      exact Fin.ext (by omega) }

/-- The word of a serpentine bottom tangle. -/
theorem slices_serpentine (hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _) :
    (serpentine k P hP).diagram.slices = serpentineCups (fun _ => ()) k ++
      (braidSlices (bottomEnds (∑ i, (k i + 1))) P ++
        pairCaps (List.replicate (∑ i, (k i + 1)) upEnd)) := by
  show serpentineWord k P (fun _ => ()) = _
  rw [serpentineWord, serpentineLine_unit, serpentineCaps_unit]

end BottomTangleDiagram

end Canon
