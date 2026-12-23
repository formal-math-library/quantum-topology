/-
The rim of a band from the turns along segments of darts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPoints
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SubdividedRim

/-!
# Rims read from turns

Segments of darts of a decomposition that make up the sides of a band, follow each other by the
turns of its spine and are arranged as the word of a tree are a subdivided rim of the band, each
side paired with the one across its edge.

## Main results

* `TreeShape.IsSegmentWord.map`, `TreeShape.IsSegmentWord.append`: segment words.
* `IsBandIn.exists_subdividedRim`: **the rim.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

namespace TreeShape

variable {X X' : Type*} {back : X → X} {back' : X' → X'} {T : TreeShape} {w as cs : List X}

/-- Segments renamed by a map that commutes with turning the arcs back. -/
theorem IsSegmentWord.map (g : X → X') (h : IsSegmentWord back T w as cs)
    (hg : ∀ A ∈ as, g (back A) = back' (g A)) :
    IsSegmentWord back' T (w.map g) (as.map g) (cs.map g) := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf (ih hg)
  | spike _ _ ih ih' =>
    simp only [List.map_cons, List.map_append, hg _ List.mem_cons_self]
    exact .spike (ih fun A hA => hg A (by simp [hA])) (ih' fun A hA => hg A (by simp [hA]))

/-- Segment words of two shapes joined. -/
theorem IsSegmentWord.append {T' : TreeShape} {w' as' cs' : List X}
    (h : IsSegmentWord back T w as cs) (h' : IsSegmentWord back T' w' as' cs') :
    IsSegmentWord back (T.append T') (w ++ w') (as ++ as') (cs ++ cs') := by
  induction h with
  | nil => exact h'
  | leaf _ ih => exact .leaf ih
  | @spike a r w w₁ as as₁ cs cs₁ A ha _ _ ih' =>
    simp only [List.cons_append, List.append_assoc]
    exact .spike ha ih'

end TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}

open Classical in
/-- **The rim from turns.**  The sides of the band are the darts of the segments `SD`, arranged
as the word of `T` with the arcs `AD`, followed by the turns of the spine; the arcs have sides of
the band on both sides. -/
theorem IsBandIn.exists_subdividedRim (h : IsBandIn S M o base Y Γ j disc) {T : TreeShape}
    {SD AD : List (List D)} {cs : List κ} (hcs : ∀ c, c ∈ cs)
    (hw : T.IsSegmentWord (fun A => (A.map M.flip).reverse) SD AD
      (cs.map fun c => ((S.side c).map j).reverse))
    (hne : ∀ A ∈ SD, A ≠ []) {d₀ : D} (hd₀ : SD.flatten.head? = some d₀)
    (hnd : SD.flatten.Nodup)
    (hrange : ∀ x, (Y (M.face x) = none ∧ M.edge x ∈ Γ) ↔ x ∈ SD.flatten)
    (hchain : SD.flatten.IsChain fun x y => IsNextIn M Γ y (M.flip x))
    (hclose : ∀ x, SD.flatten.getLast? = some x → IsNextIn M Γ d₀ (M.flip x)) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)),
      IsSubdividedRim S pair b₀ T arcs cs segs ∧ segs.map (·.map j) = SD ∧
      arcs.map (·.map j) = AD ∧ j b₀ = d₀ ∧ (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) ∧
      ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none := by
  have hinj := h.cutRim.injective
  have hmem : ∀ x, x ∈ SD.flatten ↔ ∃ b, j b = x := fun x => by
    rw [← hrange]
    exact (Set.ext_iff.1 h.cutRim.range_eq x).symm
  obtain ⟨b₀, hb₀⟩ := (hmem d₀).1 (List.mem_of_head? hd₀)
  have : Nonempty Rm := ⟨b₀⟩
  set g : D → Rm := Function.invFun j
  have hg : ∀ b, g (j b) = b := Function.leftInverse_invFun hinj
  have hjg : ∀ x ∈ SD.flatten, j (g x) = x := fun x hx => by
    obtain ⟨b, rfl⟩ := (hmem x).1 hx
    rw [hg]
  let pair : Rm → Rm := fun b => if hb : ∃ b', j b' = M.flip (j b) then hb.choose else b
  have hflip : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b) := fun b hb => by
    by_cases h' : ∃ b', j b' = M.flip (j b)
    · simp only [pair, dif_pos h']
      exact h'.choose_spec.symm
    · exact absurd (by simp only [pair, dif_neg h']) hb
  have hself : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none := fun b hb e => by
    have he : M.edge (M.flip (j b)) ∈ Γ := (h.edge_mem b).2
    obtain ⟨b', hb'⟩ := (hmem _).1 ((hrange _).1 ⟨e, he⟩)
    have h' : ∃ b', j b' = M.flip (j b) := ⟨b', hb'⟩
    simp only [pair, dif_pos h'] at hb
    exact M.flip_ne (j b) (by rw [← h'.choose_spec, hb])
  have hpair : ∀ b b', j b' = M.flip (j b) → pair b = b' := fun b b' e => by
    have h' : ∃ b', j b' = M.flip (j b) := ⟨b', e⟩
    simp only [pair, dif_pos h']
    exact hinj (h'.choose_spec.trans e.symm)
  have hsub : ∀ A ∈ AD, A ∈ SD ∧ (A.map M.flip).reverse ∈ SD := fun A hA =>
    ⟨hw.perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hA)),
      hw.perm.mem_iff.2 (List.mem_append_right _ (List.mem_map.2 ⟨A, hA, rfl⟩))⟩
  have harc : ∀ A ∈ AD, ∀ x ∈ A, pair (g x) = g (M.flip x) ∧ pair (pair (g x)) = g x := by
    intro A hA x hx
    have hx' := hjg x (List.mem_flatten.2 ⟨A, (hsub A hA).1, hx⟩)
    have hfx := hjg (M.flip x) (List.mem_flatten.2 ⟨_, (hsub A hA).2,
      List.mem_reverse.2 (List.mem_map_of_mem hx)⟩)
    have e := hpair (g x) (g (M.flip x)) (by rw [hx', hfx])
    exact ⟨e, by rw [e]; exact hpair _ _ (by rw [hx', hfx, M.flip_flip])⟩
  have hmapj : (SD.map (·.map g)).map (·.map j) = SD := by
    rw [List.map_map]
    refine (List.map_congr_left fun A hA => ?_).trans (List.map_id _)
    rw [Function.comp_apply, List.map_map]
    exact (List.map_congr_left fun x hx => hjg x (List.mem_flatten.2 ⟨A, hA, hx⟩)).trans
      (List.map_id _)
  have hflat : (SD.map (·.map g)).flatten = SD.flatten.map g := List.map_flatten.symm
  have hcirc : (cs.map fun c => ((S.side c).map j).reverse).map (·.map g) =
      cs.map fun c => (S.side c).reverse := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    rw [Function.comp_apply, List.map_reverse, List.map_map]
    exact congrArg _ ((List.map_congr_left fun b _ => hg b).trans (List.map_id _))
  refine ⟨pair, b₀, AD.map (·.map g), SD.map (·.map g), ⟨?_, ?_, ?_, ?_, ?_, ?_, hcs⟩, hmapj,
    ?_, hb₀, hflip, hself⟩
  · have := hw.map (back' := fun A => (A.map pair).reverse) (·.map g) fun A hA => ?_
    · rwa [hcirc] at this
    · rw [List.map_reverse, List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun x hx => ((harc A hA x hx).1).symm)
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    simpa using hne B hB
  · rw [hflat]
    refine iterate_minimalPeriod_eq_of_isChain _ ?_ ?_ ?_ ?_
    · refine hnd.map_on fun x hx y hy e => ?_
      rw [← hjg x hx, ← hjg y hy, e]
    · rw [List.isChain_map]
      refine hchain.imp_of_mem_imp fun x y hx hy hxy => ?_
      rw [Equiv.Perm.inv_eq_iff_eq]
      refine hinj (M.flip.injective ?_)
      rw [hjg x hx]
      refine IsNextIn.unique ?_ (h.isNextIn_next (g y)) ?_ (h.edge_mem _).2
      · rwa [hjg y hy]
      · rw [M.edge_flip_eq]
        exact ((hrange x).2 hx).2
    · rw [List.getLast?_map, List.head?_map, Option.map_map, hd₀]
      obtain ⟨x, hx⟩ : ∃ x, SD.flatten.getLast? = some x :=
        ⟨_, List.getLast?_eq_some_getLast fun e => by simp [e] at hd₀⟩
      rw [hx, Option.map_some, Option.map_some, Function.comp_apply, Option.some.injEq,
        Equiv.Perm.inv_eq_iff_eq]
      refine hinj (M.flip.injective ?_)
      have hx' := List.mem_of_getLast? hx
      rw [hjg x hx', ← hb₀, hg]
      refine IsNextIn.unique (hb₀ ▸ hclose x hx) (h.isNextIn_next b₀) ?_ (h.edge_mem _).2
      rw [M.edge_flip_eq]
      exact ((hrange x).2 hx').2
    · rw [List.head?_map, hd₀, Option.map_some, ← hb₀, hg]
  · intro b
    rw [hflat]
    exact List.mem_map.2 ⟨j b, (hmem _).2 ⟨b, rfl⟩, hg b⟩
  · intro b hb
    obtain ⟨B, hB, hbB⟩ := List.mem_flatten.1 hb
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hbB
    exact (harc A hA x hx).2
  · intro c b hb
    by_contra hne'
    have hd : M.flip (j b) ∈ walk M (base.1 (disc c)) := by
      rw [← h.side_eq]
      exact List.mem_map_of_mem hb
    have e : M.face (M.flip (j b)) = disc c := ((mem_walk_iff M _ _).1 hd).trans (base.2 _)
    have := h.face_side (pair b)
    rw [← hflip b hne', e, h.colour_eq] at this
    exact Option.some_ne_none _ this
  · rw [List.map_map]
    refine (List.map_congr_left fun A hA => ?_).trans (List.map_id _)
    rw [Function.comp_apply, List.map_map]
    exact (List.map_congr_left fun x hx =>
      hjg x (List.mem_flatten.2 ⟨A, (hsub A hA).1, hx⟩)).trans (List.map_id _)

end ShortProofs.TuraevViroExtended
