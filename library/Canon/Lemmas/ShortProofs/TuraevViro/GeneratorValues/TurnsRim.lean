/-
Subdivided rims from the turns between paths of one length.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOfTurns

/-!
# Subdivided rims from paths

A band whose spine is made of paths of one length, some of them arcs and the others circles around
its discs, has a subdivided rim along a plane tree when the turns at the ends of the paths follow
the segment word of the tree: the segments of darts of `IsBandIn.exists_subdividedRim` are the
paths read in either direction, and the discs those beyond the circles.

## Main definitions

* `pathStart`, `pathStop`, `pathDarts`: paths read in either direction.

## Main results

* `IsBandIn.exists_pathRim`: **the rim.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet
open TensorCat

variable {D V E F : Type t} [Finite D] {n N : ℕ}

/-- The first dart of a path read in either direction. -/
def pathStart (M : CombinatorialMapB D V E F) (p : Fin n → Fin (N + 1) → D) (s : Fin n × Bool) :
    D :=
  cond s.2 (p s.1 0) (M.flip (p s.1 (Fin.last N)))

/-- The last dart of a path read in either direction. -/
def pathStop (M : CombinatorialMapB D V E F) (p : Fin n → Fin (N + 1) → D) (s : Fin n × Bool) :
    D :=
  cond s.2 (p s.1 (Fin.last N)) (M.flip (p s.1 0))

/-- The darts of a path read in either direction. -/
def pathDarts (M : CombinatorialMapB D V E F) (p : Fin n → Fin (N + 1) → D) (s : Fin n × Bool) :
    List D :=
  cond s.2 (List.ofFn (p s.1)) (List.ofFn fun a => M.flip (p s.1 a)).reverse

variable {M : CombinatorialMapB D V E F} {Γ : Set E} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {Rm κ : Type t} {S : BandShape C Rm κ} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {j : Rm → D}
  {disc : κ → F}

open Classical in
/-- **The rim from the turns.**  The arcs `la`, each in the direction in which it is first read,
and the circles `lc`, read forwards on the side of the band, are all the paths `p`, and `w` is a
segment word of the tree `T` in them whose consecutive segments turn into each other. -/
theorem IsBandIn.exists_pathRim (h : IsBandIn S M o base Y Γ j disc)
    (p : Fin n → Fin (N + 1) → D)
    (hinj : Function.Injective fun x : Fin n × Fin (N + 1) × Bool =>
      cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1)))
    (hΓ : ∀ d, M.edge d ∈ Γ ↔ ∃ i a, d = p i a ∨ d = M.flip (p i a))
    {T : TreeShape} {w la : List (Fin n × Bool)} {lc : List (Fin n)} {s₀ : Fin n × Bool}
    (hw : T.IsSegmentWord (fun s => (s.1, !s.2)) w la (lc.map fun i => (i, true)))
    (hne₀ : lc ≠ []) (hn : (la.map Prod.fst ++ lc).Nodup)
    (hall : ∀ i, i ∈ la.map Prod.fst ++ lc)
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ i ∈ la.map Prod.fst)
    (hinner : ∀ i (a : Fin N), IsNextIn M Γ (M.flip (p i a.castSucc)) (p i a.succ) ∧
      IsNextIn M Γ (p i a.succ) (M.flip (p i a.castSucc)))
    (hcircle : ∀ i ∈ lc, IsNextIn M Γ (M.flip (p i (Fin.last N))) (p i 0))
    (hturn : w.IsChain fun s s' => IsNextIn M Γ (pathStart M p s') (M.flip (pathStop M p s)))
    (hhead : w.head? = some s₀) (hclose : ∀ s ∈ w.getLast?,
      IsNextIn M Γ (pathStart M p s₀) (M.flip (pathStop M p s)))
    (hbase : ∀ i ∈ lc, ∀ a, base.1 (M.face (M.flip (p i a))) = M.flip (p i a) →
      a = Fin.last N) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)) (c : Fin n → κ),
      IsSubdividedRim S pair b₀ T arcs (lc.map c) segs ∧
      segs.map (·.map j) = w.map (pathDarts M p) ∧ arcs.map (·.map j) = la.map (pathDarts M p) ∧
      j b₀ = pathStart M p s₀ ∧
      (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) ∧
      ∀ i ∈ lc, ∀ a, disc (c i) = M.face (M.flip (p i a)) := by
  set arcs := la.map Prod.fst
  obtain ⟨hla, hlc, hdisj⟩ := List.nodup_append.1 hn
  have hcirc : ∀ {i}, i ∈ lc → i ∉ arcs := fun hi hi' => hdisj _ hi' _ hi rfl
  have hoff : ∀ i ∈ lc, ∀ a, Y (M.face (M.flip (p i a))) ≠ none := fun i hi a e =>
    hcirc hi ((hY' i a).1 e)
  -- the segments
  set seg := pathDarts M p with hseg
  have hcs : ∀ {s}, s ∈ w → s.1 ∈ arcs ∨ s.1 ∈ lc ∧ s.2 = true := fun {s} hs => by
    simp only [hw.perm.mem_iff, List.mem_append, List.mem_map] at hs
    rcases hs with (hs | ⟨i, hi, rfl⟩) | ⟨t', hs, rfl⟩
    exacts [Or.inl (List.mem_map_of_mem hs), Or.inr ⟨hi, rfl⟩,
      Or.inl (List.mem_map.2 ⟨t', hs, rfl⟩)]
  have hcov : ∀ i s, i ∈ arcs ∨ s = true → (i, s) ∈ w := fun i s hi => by
    simp only [hw.perm.mem_iff, List.mem_append, List.mem_map]
    rcases List.mem_append.1 (hall i) with h' | h'
    · obtain ⟨⟨i, s'⟩, hs', rfl⟩ := List.mem_map.1 h'
      rcases Bool.eq_or_eq_not s s' with rfl | rfl
      exacts [Or.inl (Or.inl hs'), Or.inr ⟨_, hs', rfl⟩]
    · obtain rfl : s = true := hi.resolve_left (hcirc h')
      exact Or.inl (Or.inr ⟨i, h', rfl⟩)
  have hne : ∀ s, seg s ≠ [] := by rintro ⟨i, _ | _⟩ <;> simp [hseg, pathDarts]
  have hsh : ∀ s, (seg s).head? = some (pathStart M p s) := by
    rintro ⟨i, _ | _⟩ <;> simp only [hseg, pathDarts, pathStart, cond_true, cond_false,
      List.head?_reverse, head?_ofFn_succ, getLast?_ofFn_succ]
  have hsl : ∀ s, (seg s).getLast? = some (pathStop M p s) := by
    rintro ⟨i, _ | _⟩ <;> simp only [hseg, pathDarts, pathStop, cond_true, cond_false,
      List.getLast?_reverse, head?_ofFn_succ, getLast?_ofFn_succ]
  have hmem : ∀ {s x}, x ∈ seg s ↔ ∃ a, cond s.2 (p s.1 a) (M.flip (p s.1 a)) = x := by
    rintro ⟨i, _ | _⟩ x <;> simp only [hseg, pathDarts, cond_true, cond_false, List.mem_reverse,
      List.mem_ofFn]
  have hwn : w.Nodup := by
    refine hw.perm.nodup_iff.2 ?_
    have hlan : la.Nodup := hla.of_map _
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hlan,
      hlc.map fun _ _ e => (Prod.ext_iff.1 e).1, fun x hx y hy e => ?_⟩,
      hlan.map fun x y e => ?_, fun x hx y hy e => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hcirc hi (List.mem_map.2 ⟨x, hx, by rw [e]⟩)
    · simpa [Prod.ext_iff] using e
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 hx with hx | hx
      · have := List.inj_on_of_nodup_map hla hx hz (by simp [e])
        simp [Prod.ext_iff, this] at e
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hcirc hi (List.mem_map.2 ⟨z, hz, (congrArg Prod.fst e).symm⟩)
  have hnod : (w.map seg).flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨?_, List.pairwise_map.2 (hwn.imp ?_)⟩
    · intro A hA
      obtain ⟨⟨i, s⟩, -, rfl⟩ := List.mem_map.1 hA
      cases s <;> simp only [hseg, pathDarts, cond_true, cond_false, List.nodup_reverse] <;>
        refine List.nodup_ofFn.2 fun a b e => ?_
      exacts [congrArg (·.2.1) (hinj (a₁ := (i, a, false)) (a₂ := (i, b, false)) e),
        congrArg (·.2.1) (hinj (a₁ := (i, a, true)) (a₂ := (i, b, true)) e)]
    · rintro ⟨i, s⟩ ⟨i', s'⟩ hne' b hb hb'
      obtain ⟨a, e⟩ := hmem.1 hb
      obtain ⟨a', e'⟩ := hmem.1 hb'
      have := hinj (a₁ := (i, a, s)) (a₂ := (i', a', s')) (e.trans e'.symm)
      exact hne' (by simp_all)
  have hchain : (w.map seg).flatten.IsChain fun x y => IsNextIn M Γ y (M.flip x) := by
    refine (List.isChain_flatten (by simp [hne])).2 ⟨?_, (List.isChain_map seg).2 ?_⟩
    · intro A hA
      obtain ⟨⟨i, s⟩, -, rfl⟩ := List.mem_map.1 hA
      cases s
      · simp only [hseg, pathDarts, cond_false]
        refine List.isChain_reverse.2 <| List.isChain_iff_getElem.2 fun m hm => ?_
        simp only [List.getElem_ofFn, M.flip_flip]
        rw [List.length_ofFn] at hm
        exact (hinner i ⟨m, by omega⟩).1
      · simp only [hseg, pathDarts, cond_true]
        refine List.isChain_iff_getElem.2 fun m hm => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]
        rw [List.length_ofFn] at hm
        exact (hinner i ⟨m, by omega⟩).2
    · refine List.isChain_iff_getElem.2 fun m hm x hx y hy => ?_
      rw [hsl, Option.mem_def, Option.some.injEq] at hx
      rw [hsh, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ List.isChain_iff_getElem.1 hturn m hm
  obtain ⟨rest, hrest⟩ : ∃ rest, w = s₀ :: rest := List.head?_eq_some_iff.1 hhead
  have hhd : (w.map seg).flatten.head? = some (pathStart M p s₀) := by
    rw [hrest, List.map_cons, List.flatten_cons, List.head?_append, hsh, Option.some_or]
  have hlast : ∀ x, (w.map seg).flatten.getLast? = some x →
      IsNextIn M Γ (pathStart M p s₀) (M.flip x) := fun x hx => by
    obtain ⟨s, hs⟩ : ∃ s, w.getLast? = some s :=
      ⟨_, List.getLast?_eq_some_getLast (by simp [hrest])⟩
    obtain ⟨w', e⟩ := List.getLast?_eq_some_iff.1 hs
    rw [e, List.map_append, List.flatten_append, List.getLast?_append] at hx
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      hsl, Option.some_or, Option.some.injEq] at hx
    exact hx ▸ hclose s hs
  have hrange : ∀ x, (Y (M.face x) = none ∧ M.edge x ∈ Γ) ↔ x ∈ (w.map seg).flatten := by
    intro x
    rw [List.mem_flatten]
    constructor
    · rintro ⟨hx, hxΓ⟩
      obtain ⟨i, a, rfl | rfl⟩ := (hΓ x).1 hxΓ
      · exact ⟨_, List.mem_map_of_mem (hcov i _ (Or.inr rfl)), hmem.2 ⟨a, rfl⟩⟩
      · exact ⟨_, List.mem_map_of_mem (hcov i false (Or.inl ((hY' i a).1 hx))), hmem.2 ⟨a, rfl⟩⟩
    · rintro ⟨_, hA, hx⟩
      obtain ⟨⟨i, s⟩, hs, rfl⟩ := List.mem_map.1 hA
      obtain ⟨a, rfl⟩ := hmem.1 hx
      cases s
      · exact ⟨(hY' i a).2 ((hcs hs).resolve_right (by simp)), (hΓ _).2 ⟨i, a, Or.inr rfl⟩⟩
      · exact ⟨hY i a, (hΓ _).2 ⟨i, a, Or.inl rfl⟩⟩
  -- the circles
  have hrot : ∀ x y, IsNextIn M Γ x y → Y (M.face x) ≠ none → M.rot x = y := by
    rintro x y ⟨m, hm₁, hm₂⟩ hx
    rcases m with _ | m
    · exact hm₁
    · refine absurd (h.cutRim.face_mem (M.flip (M.rot x)) ?_) ?_
      · rw [M.edge_flip_eq]
        exact hm₂ 0 (Nat.succ_pos m)
      · intro e
        refine hx ((congrArg Y ((congrArg M.face ?_).trans
          (face_next M (M.flip (M.rot x))))).trans e)
        exact (M.rot.symm_apply_apply x).symm.trans (congrArg _ (M.flip_flip _).symm)
  have hwalk : ∀ i ∈ lc, walk M (M.flip (p i (Fin.last N))) =
      (List.ofFn fun a => M.flip (p i a)).reverse := fun i hi => by
    refine iterate_minimalPeriod_eq_of_isChain _ ?_ (List.isChain_reverse.2 ?_) ?_ ?_
    · refine List.nodup_reverse.2 (List.nodup_ofFn.2 fun a b e => ?_)
      exact congrArg (fun x => x.2.1) (hinj (a₁ := (i, a, false)) (a₂ := (i, b, false)) e)
    · refine List.isChain_iff_getElem.2 fun m hm => ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      rw [List.length_ofFn] at hm
      rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (hrot _ _ (hinner i ⟨m, by omega⟩).1 (hoff i hi _)).symm
    · simp only [List.getLast?_reverse, List.head?_reverse, head?_ofFn_succ, getLast?_ofFn_succ,
        Option.map_some]
      rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Option.some.injEq,
        Equiv.symm_apply_eq]
      exact (hrot _ _ (hcircle i hi) (hoff i hi _)).symm
    · rw [List.head?_reverse, getLast?_ofFn_succ]
  have hκ : Nonempty (Fin n → κ) := by
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil lc hne₀
    exact ⟨fun _ => (h.exists_disc _ (hoff i₀ hi₀ 0)).choose⟩
  have hcd : ∀ i, ∃ c, i ∈ lc → disc c = M.face (M.flip (p i (Fin.last N))) := fun i => by
    by_cases hi : i ∈ lc
    · exact (h.exists_disc _ (hoff i hi _)).imp fun _ e _ => e
    · exact ⟨hκ.some i, fun hi' => absurd hi' hi⟩
  choose c hc' using hcd
  have hface : ∀ i ∈ lc, ∀ a, M.face (M.flip (p i a)) = M.face (M.flip (p i (Fin.last N))) :=
    fun i hi a => by
      have h' : M.flip (p i a) ∈ walk M (M.flip (p i (Fin.last N))) := by
        rw [hwalk i hi, List.mem_reverse]
        exact List.mem_ofFn.2 ⟨a, rfl⟩
      exact (mem_walk_iff M _ _).1 h'
  have hbase' : ∀ i ∈ lc,
      base.1 (M.face (M.flip (p i (Fin.last N)))) = M.flip (p i (Fin.last N)) := fun i hi => by
    obtain ⟨x, hx⟩ : ∃ x, base.1 (M.face (M.flip (p i (Fin.last N)))) = x := ⟨_, rfl⟩
    have hm : x ∈ walk M (M.flip (p i (Fin.last N))) :=
      (mem_walk_iff M _ _).2 (hx ▸ base.2 _)
    rw [hwalk i hi, List.mem_reverse, List.mem_ofFn] at hm
    obtain ⟨a, rfl⟩ := hm
    obtain rfl := hbase i hi a (by rw [hface i hi a]; exact hx)
    exact hx
  have hside : ∀ i ∈ lc, ((S.side (c i)).map j).reverse = seg (i, true) := fun i hi => by
    refine List.reverse_eq_iff.2 ((List.map_injective_iff.2 M.flip.injective) ?_)
    rw [List.map_map]
    show (S.side (c i)).map (fun b => M.flip (j b)) = _
    rw [h.side_eq, hc' i hi, hbase' i hi, hwalk i hi]
    simp [hseg, pathDarts, List.map_ofFn, Function.comp_def]
  have hdiscs : ∀ i', i' ∈ lc.map c := fun i' => by
    have hi₀ : Y (M.face (base.1 (disc i'))) ≠ none := by
      rw [base.2, h.colour_eq]
      simp
    obtain ⟨i, a, e | e⟩ := (hΓ (base.1 (disc i'))).1
      (by_contra fun hn' => hi₀ (h.cutRim.face_mem _ hn'))
    · exact absurd (hY i a) (e ▸ hi₀)
    · have hi : i ∈ lc := (List.mem_append.1 (hall i)).resolve_left fun hi =>
        hi₀ (e ▸ (hY' i a).2 hi)
      exact List.mem_map.2 ⟨i, hi,
        (h.disc_injective (by rw [hc' i hi, ← base.2 (disc i'), e, hface i hi a])).symm⟩
  have hwd : T.IsSegmentWord (fun A => (A.map M.flip).reverse) (w.map seg) (la.map seg)
      ((lc.map c).map fun c => ((S.side c).map j).reverse) := by
    rw [show ((lc.map c).map fun c => ((S.side c).map j).reverse) =
        (lc.map fun i => (i, true)).map seg by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i hi => hside i hi]
    refine hw.map seg fun s _ => ?_
    obtain ⟨i, _ | _⟩ := s <;>
      simp [hseg, pathDarts, List.map_ofFn, Function.comp_def, M.flip_flip, -List.ofFn_succ]
  obtain ⟨pair, b₀, as, segs, hR, hsegs, has, hb₀, hpair, hpair'⟩ :=
    h.exists_subdividedRim hdiscs hwd (fun A hA => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hA
      exact hne s) hhd hnod hrange hchain hlast
  exact ⟨pair, b₀, as, segs, c, hR, hsegs, has, hb₀, hpair, hpair',
    fun i hi a => (hc' i hi).trans (hface i hi a).symm⟩

end ShortProofs.TuraevViroExtended

end
