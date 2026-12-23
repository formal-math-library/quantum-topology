import Canon.Lemmas.WFoam.SKTG.Generation.Net

/-!
# The unzip on nets

The unzip of an edge between a vertex of the family `true` and a vertex of the other family, in
the two forms that are used: the four edges next to it are joined in pairs, or one pair of them
is the edge that closes up to a new component.

## Main results

* `WFoamB.SKTG.Net.Holds.unzip`, `WFoamB.SKTG.Net.Holds.unzipLoop`.
-/

namespace WFoamB

namespace SKTG

open Diagram

namespace Net

/-- The number of the vertex that becomes `j` when `v` and `w` are removed. -/
def raise (v w j : ℕ) : ℕ :=
  if j < min v w then j else if j + 1 < max v w then j + 1 else j + 2

/-- The list with the members `v` and `w` removed. -/
def drop₂ {α : Type} (L : List α) (v w : ℕ) : List α :=
  (L.eraseIdx (max v w)).eraseIdx (min v w)

/-- The renaming of the ends after the removal of the vertices `v` and `w`. -/
def shift₂ (v w : ℕ) : End → End :=
  End.map id (shiftDown [v, w]) id

theorem raise_spec {v w j n : ℕ} (_hne : v ≠ w) (hv : v < n) (hw : w < n) (hj : j < n - 2) :
    raise v w j < n ∧ raise v w j ≠ v ∧ raise v w j ≠ w ∧
      shiftDown [v, w] (raise v w j) = j := by
  simp only [raise, shiftDown_pair]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem length_drop₂ {α : Type} (L : List α) {v w : ℕ} (hne : v ≠ w) (hv : v < L.length)
    (hw : w < L.length) : (drop₂ L v w).length = L.length - 2 := by
  rw [drop₂, List.length_eraseIdx_of_lt (by rw [List.length_eraseIdx_of_lt (by omega)]; omega),
    List.length_eraseIdx_of_lt (by omega)]
  omega

theorem getD_drop₂ {α : Type} (L : List α) {v w j : ℕ} (hne : v ≠ w) (hv : v < L.length)
    (hw : w < L.length) (hj : j < L.length - 2) (x : α) :
    (drop₂ L v w).getD j x = L.getD (raise v w j) x := by
  have h1 : j < (drop₂ L v w).length := by rwa [length_drop₂ L hne hv hw]
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (raise_spec hne hv hw hj).1]
  simp only [drop₂, List.getElem_eraseIdx, raise]
  split_ifs <;> first | rfl | omega

theorem shift₂_inj {v w : ℕ} (hne : v ≠ w) {a b : End} (ha : ∀ l, a ≠ End.leg v l ∧ a ≠ End.leg w l)
    (hb : ∀ l, b ≠ End.leg v l ∧ b ≠ End.leg w l) (h : shift₂ v w a = shift₂ v w b) : a = b := by
  rcases a with i | ⟨x, l⟩ | c <;> rcases b with i' | ⟨y, l'⟩ | c' <;>
    simp only [shift₂, End.map] at h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · cases h
  · obtain ⟨h1, rfl⟩ := leg_inj.1 h
    have hx : x ≠ v ∧ x ≠ w := ⟨fun e => (ha l).1 (by rw [e]; rfl),
      fun e => (ha l).2 (by rw [e]; rfl)⟩
    have hy : y ≠ v ∧ y ≠ w := ⟨fun e => (hb l).1 (by rw [e]; rfl),
      fun e => (hb l).2 (by rw [e]; rfl)⟩
    rw [shiftDown_pair, shiftDown_pair] at h1
    have : x = y := by split_ifs at h1 <;> omega
    rw [this]
  · cases h
  · cases h
  · cases h
  · exact h

/-- The pairs that are left have the ends of the skeleton without `v` and `w`. -/
theorem perm_shift₂ {k N v w : ℕ} (hne : v ≠ w) (hv : v < N) (hw : w < N) {R : List End}
    (h : ([End.leg v 0, End.leg v 1, End.leg v 2, End.leg w 0, End.leg w 1, End.leg w 2] ++
      R).Perm (skelEnds k N 0)) : (R.map (shift₂ v w)).Perm (skelEnds k (N - 2) 0) := by
  have hV : (List.range N).Perm (v :: w :: (((List.range N).erase v).erase w)) := by
    refine (List.perm_cons_erase (List.mem_range.2 hv)).trans (List.Perm.cons _ ?_)
    exact List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 (List.mem_range.2 hw))
  set V' := ((List.range N).erase v).erase w
  have h' : (skelEnds k N 0).Perm
      ([End.leg v 0, End.leg v 1, End.leg v 2, End.leg w 0, End.leg w 1, End.leg w 2] ++
        skelEndsOn (List.range k) V' 0) := by
    rw [skelEnds_eq_on]
    refine (skelEndsOn_perm (List.Perm.refl _) hV 0).trans ?_
    simp only [skelEndsOn, List.range_zero, List.map_nil, List.append_nil, List.flatMap_cons]
    rw [← List.append_assoc [End.leg v 0, End.leg v 1, End.leg v 2]]
    exact List.perm_append_comm_assoc _ _ _
  have hR := ((List.perm_append_left_iff _).1 (h.trans h')).map (shift₂ v w)
  refine hR.trans ?_
  rw [shift₂, map_skelEndsOn, List.map_id, skelEnds_eq_on]
  exact skelEndsOn_perm (List.Perm.refl _) (map_shiftDown_pair_perm hv hw hne) 0

theorem getD_signs (U : Net) {u : ℕ} (h : u < U.fams.length) : U.signs.getD u true =
    (U.fams.getD u true == (into U.pairs (End.leg u 1) == into U.pairs (End.leg u 2))) := by
  simp [signs, List.getD_eq_getElem?_getD, List.getElem?_range h]

/-- The signs of the remaining vertices after an unzip. -/
theorem signs_drop₂ {k n n' v w : ℕ} {fs : List Bool} {L L' : List (End × End)} (hne : v ≠ w)
    (hv : v < fs.length) (hw : w < fs.length)
    (hL : ∀ u l, u ≠ v → u ≠ w → into L (End.leg u l) = into L' (End.leg u l))
    (hclean : ∀ e ∈ ports L', ∀ l, e ≠ End.leg v l ∧ e ≠ End.leg w l) :
    drop₂ (signs ⟨k, fs, L, n⟩) v w =
      signs ⟨k, drop₂ fs v w, L'.map (Prod.map (shift₂ v w) (shift₂ v w)), n'⟩ := by
  have hl : (signs ⟨k, fs, L, n⟩).length = fs.length := length_signs _
  refine List.ext_getElem ?_ fun j h1 h2 => ?_
  · rw [length_drop₂ _ hne (by omega) (by omega), hl, length_signs, length_drop₂ _ hne hv hw]
  have hj : j < fs.length - 2 := by
    rw [length_signs, length_drop₂ _ hne hv hw] at h2
    exact h2
  obtain ⟨hu, huv, huw, hs⟩ := raise_spec hne hv hw hj
  rw [← List.getD_eq_getElem _ true h1, ← List.getD_eq_getElem _ true h2,
    getD_drop₂ _ hne (by omega) (by omega) (by omega)]
  have hinto : ∀ l, into L (End.leg (raise v w j) l) =
      into (L'.map (Prod.map (shift₂ v w) (shift₂ v w))) (End.leg j l) := fun l => by
    rw [hL _ l huv huw]
    simp only [into]
    refine decide_eq_decide.2 ?_
    rw [List.map_map, List.mem_map, List.mem_map]
    have e : shift₂ v w (End.leg (raise v w j) l) = End.leg j l :=
      congrArg (fun x => End.leg x l) hs
    constructor
    · rintro ⟨p, hp, hpe⟩
      exact ⟨p, hp, by simp [hpe, e]⟩
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p, hp, shift₂_inj hne (hclean _ (mem_ports_snd hp)) (fun l' => ?_) (hpe.trans e.symm)⟩
      exact ⟨fun h => huv (leg_inj.1 h).1, fun h => huw (leg_inj.1 h).1⟩
  simp only [signs, List.getD_eq_getElem?_getD, List.getElem?_map, length_drop₂ _ hne hv hw,
    List.getElem?_range hu, List.getElem?_range hj, Option.map_some, Option.getD_some, hinto]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_drop₂ _ hne hv hw hj]

/-- A diagram without marks given by its pairs of ends. -/
def ofPairs (k : ℕ) (vs : List Bool) (L : List (End × End)) (n : ℕ) : Diagram Unit :=
  Diagram.mk k vs 0 (L.map fun p => (p.1, [], p.2)) (List.replicate n []) []

/-- Joining the two edges at one end. -/
theorem fuse_ofPairs {k n : ℕ} {vs : List Bool} {L M : List (End × End)} {a b e : End}
    (h : L.Perm ((a, e) :: (e, b) :: M)) (ha : a ≠ e) (hb : b ≠ e) (hM : e ∉ ports M) :
    ∃ L', fuse e (ofPairs k vs L n) = ofPairs k vs L' n ∧ L'.Perm ((a, b) :: M) := by
  have hinj : Function.Injective fun p : End × End => ((p.1, [], p.2) : Strand) :=
    fun p q h => Prod.ext (congrArg Prod.fst h :) (congrArg (fun t : Strand => t.2.2) h :)
  have key : ∀ (p : End × End → Bool) (x : End × End), x ∈ L → p x = true →
      (∀ y ∈ L, p y = true → y = x) → L.find? p = some x := fun p x hx hp hu => by
    cases hf : L.find? p with
    | none => exact absurd hp (by simpa using List.find?_eq_none.1 hf x hx)
    | some y => rw [hu y (List.mem_of_find?_eq_some hf) (List.find?_some (p := p) hf)]
  have hI : (ofPairs k vs L n).strandInto e = some (a, [], e) := by
    have := key (fun p => decide (p.2 = e)) (a, e) (h.mem_iff.2 List.mem_cons_self) (by simp)
      (fun y hy hye => by
        rcases List.mem_cons.1 (h.mem_iff.1 hy) with rfl | hy
        · rfl
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd (of_decide_eq_true hye) hb
        · exact absurd (of_decide_eq_true hye) fun e' => hM (e' ▸ mem_ports_snd hy))
    simp [ofPairs, Diagram.strandInto, List.find?_map, this]
  have hF : (ofPairs k vs L n).strandFrom e = some (e, [], b) := by
    have := key (fun p => decide (p.1 = e)) (e, b)
      (h.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
      (fun y hy hye => by
        rcases List.mem_cons.1 (h.mem_iff.1 hy) with rfl | hy
        · exact absurd (of_decide_eq_true hye) ha
        rcases List.mem_cons.1 hy with rfl | hy
        · rfl
        · exact absurd (of_decide_eq_true hye) fun e' => hM (e' ▸ mem_ports_fst hy))
    simp [ofPairs, Diagram.strandFrom, List.find?_map, this]
  refine ⟨(a, b) :: (L.erase (a, e)).erase (e, b), ?_, List.Perm.cons _ ?_⟩
  · rw [fuse_of_ne hI hF fun h' => ha (congrArg Prod.fst h')]
    simp [ofPairs, setStrands, List.map_erase hinj]
  · have := (h.erase (a, e)).erase (e, b)
    simpa using this

/-- Joining an edge to itself. -/
theorem fuse_ofPairs_self {k n : ℕ} {vs : List Bool} {L M : List (End × End)} {e : End}
    (h : L.Perm ((e, e) :: M)) (hM : e ∉ ports M) :
    ∃ L', fuse e (ofPairs k vs L n) = ofPairs k vs L' (n + 1) ∧ L'.Perm M := by
  have hinj : Function.Injective fun p : End × End => ((p.1, [], p.2) : Strand) :=
    fun p q h => Prod.ext (congrArg Prod.fst h :) (congrArg (fun t : Strand => t.2.2) h :)
  have key : ∀ p : End × End → Bool, p (e, e) = true → (∀ y ∈ M, p y = false) →
      L.find? p = some (e, e) := fun p hp hu => by
    cases hf : L.find? p with
    | none => exact absurd hp (by
        simpa using List.find?_eq_none.1 hf (e, e) (h.mem_iff.2 List.mem_cons_self))
    | some y =>
      rcases List.mem_cons.1 (h.mem_iff.1 (List.mem_of_find?_eq_some hf)) with rfl | hy
      · rfl
      · exact absurd (List.find?_some (p := p) hf) (by simp [hu y hy])
  have hI : (ofPairs k vs L n).strandInto e = some (e, [], e) := by
    have := key (fun p => decide (p.2 = e)) (by simp) fun y hy =>
      decide_eq_false fun e' => hM (e' ▸ mem_ports_snd hy)
    simp [ofPairs, Diagram.strandInto, List.find?_map, this]
  have hF : (ofPairs k vs L n).strandFrom e = some (e, [], e) := by
    have := key (fun p => decide (p.1 = e)) (by simp) fun y hy =>
      decide_eq_false fun e' => hM (e' ▸ mem_ports_fst hy)
    simp [ofPairs, Diagram.strandFrom, List.find?_map, this]
  refine ⟨L.erase (e, e), ?_, by simpa using h.erase (e, e)⟩
  rw [fuse_of_eq hI hF]
  simp [ofPairs, setStrands, setLoops, List.map_erase hinj, List.replicate_succ]

/-- The unzip of a drawn net, before the joins. -/
theorem graphUnary_unzip {k n v w : ℕ} {fs : List Bool} {L : List (End × End)}
    (hv : fs.getD v true = true) (hw : fs.getD w true = false) (hne : v ≠ w)
    (hvN : v < fs.length) (hwN : w < fs.length)
    (hv1 : End.leg v 1 ∈ L.map Prod.snd) (hv2 : End.leg v 2 ∈ L.map Prod.snd)
    (hw1 : End.leg w 1 ∈ L.map Prod.fst) (hw2 : End.leg w 2 ∈ L.map Prod.fst)
    (hw1' : End.leg w 1 ∉ L.map Prod.snd) (hw2' : End.leg w 2 ∉ L.map Prod.snd) :
    let U : Net := ⟨k, fs, (End.leg v 0, End.leg w 0) :: L, n⟩
    graphUnary (Sum.inr (End.leg v 0)) U.draw =
      ((fuse (End.leg w 1) (fuse (End.leg v 2) (fuse (End.leg w 2) (fuse (End.leg v 1)
        (ofPairs k U.signs ((End.leg v 1, End.leg w 2) :: (End.leg v 2, End.leg w 1) :: L) n))))
        ).mapEnds (shift₂ v w)).setVertices (drop₂ U.signs v w) := by
  intro U
  set g := U.draw with hg
  have hsv : g.vertices.getD v true = true := by
    simp only [g, draw, vertices_mk]
    rw [getD_signs _ (by exact hvN)]
    simp only [U, hv]
    simp [into, leg_inj, hne, hv1, hv2]
  have hsw : g.vertices.getD w true = false := by
    simp only [g, draw, vertices_mk]
    rw [getD_signs _ (by exact hwN)]
    simp only [U, hw]
    simp [into, leg_inj, hw1', hw2']
  have hu : Unzippable v w g := by
    refine ⟨hne, by rw [hsv, hsw]; decide, isOut_iff.2 ?_, isOut_iff.2 ?_,
      strandFrom_isSome_iff.2 ?_, strandFrom_isSome_iff.2 ?_⟩ <;>
      simp [g, U, draw, Diagram.stops, Diagram.starts] <;> simp_all
  have hs : g.strandFrom (End.leg v 0) = some (End.leg v 0, [], End.leg w 0) := by
    simp [g, U, draw, Diagram.strandFrom]
  have e : graphUnary (Sum.inr (End.leg v 0)) g = unzipWith v w [] [] g := by
    simp [graphUnary, graphUnzip, hs, graphUnzipFrom, hu]
  rw [e, unzipWith, hs]
  simp [g, U, draw, ofPairs, setStrands, shift₂, drop₂]

section

variable {k n v w : ℕ} {fs : List Bool} {p₁ p₂ q₁ q₂ : End} {rest : List (End × End)}

/-- The nets whose edge between `v` and `w` can be unzipped. -/
theorem relisted_unzip
    (hwf : WF ⟨k, fs, (End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
      (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest, n⟩)
    (hv : fs.getD v true = true) (hw : fs.getD w true = false) :
    WF ⟨k, drop₂ fs v w, ((p₁, q₂) :: (p₂, q₁) :: rest).map
        (Prod.map (shift₂ v w) (shift₂ v w)), n⟩ ∧
      Relisted (graphUnary (Sum.inr (End.leg v 0))
          (draw ⟨k, fs, (End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
            (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest, n⟩))
        (draw ⟨k, drop₂ fs v w, ((p₁, q₂) :: (p₂, q₁) :: rest).map
          (Prod.map (shift₂ v w) (shift₂ v w)), n⟩) := by
  have hb : ∀ u l, End.leg u l ∈ ports ((End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) ::
      (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest) → u < fs.length :=
    fun u l he => by
    rcases hwf.bound he with ⟨i, -, h⟩ | ⟨x, hx, l', h⟩
    · exact absurd h.symm (fun e => Sum.inl_ne_inr e)
    · exact (leg_inj.1 h).1 ▸ hx
  have hvN : v < fs.length := hb v 0 (by simp)
  have hwN : w < fs.length := hb w 0 (by simp)
  have hperm : ([End.leg v 0, End.leg v 1, End.leg v 2, End.leg w 0, End.leg w 1,
      End.leg w 2] ++ ports ((p₁, q₂) :: (p₂, q₁) :: rest)).Perm
      (ports ((End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
        (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [ports_cons, List.cons_append, List.nil_append, List.count_cons]
    omega
  obtain ⟨hn6, hn, hdis⟩ := List.nodup_append.1 (hperm.nodup_iff.2 hwf.nodup)
  have hne : v ≠ w := fun e => by
    subst e
    simp [List.nodup_cons] at hn6
  have hclean : ∀ e ∈ ports ((p₁, q₂) :: (p₂, q₁) :: rest),
      ∀ l, e ≠ End.leg v l ∧ e ≠ End.leg w l := fun e he l =>
    ⟨fun h => hdis _ (by fin_cases l <;> simp) e he h.symm,
      fun h => hdis _ (by fin_cases l <;> simp) e he h.symm⟩
  refine ⟨?_, ?_⟩
  · show (ports _).Perm _
    rw [length_drop₂ _ hne hvN hwN]
    have e : ∀ L : List (End × End), ports (L.map (Prod.map (shift₂ v w) (shift₂ v w))) =
        (ports L).map (shift₂ v w) := fun L => by
      simp [ports, List.flatMap_map, List.map_flatMap]
    rw [e]
    exact perm_shift₂ hne hvN hwN (hperm.trans hwf)
  · have hp₁ := hclean p₁ (by simp)
    have hp₂ := hclean p₂ (by simp)
    have hq₁ := hclean q₁ (by simp)
    have hq₂ := hclean q₂ (by simp)
    have hR : ∀ l, End.leg v l ∉ ports rest ∧ End.leg w l ∉ ports rest := fun l =>
      ⟨fun h => (hclean _ (by simp [h]) l).1 rfl, fun h => (hclean _ (by simp [h]) l).2 rfl⟩
    have hR' : ∀ l, End.leg v l ∉ rest.map Prod.snd ∧ End.leg w l ∉ rest.map Prod.snd := fun l =>
      ⟨fun h => by obtain ⟨p, hp, e⟩ := List.mem_map.1 h; exact (hR l).1 (e ▸ mem_ports_snd hp),
        fun h => by obtain ⟨p, hp, e⟩ := List.mem_map.1 h; exact (hR l).2 (e ▸ mem_ports_snd hp)⟩
    have e₀ := graphUnary_unzip (k := k) (n := n)
      (L := (p₁, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: (End.leg w 2, q₂) ::
        rest) hv hw hne hvN hwN (by simp) (by simp) (by simp) (by simp)
      (by simp [leg_inj, hne.symm, (hq₁ 1).2.symm, (hq₂ 1).2.symm, (hR' 1).2])
      (by simp [leg_inj, hne.symm, (hq₁ 2).2.symm, (hq₂ 2).2.symm, (hR' 2).2])
    simp only at e₀
    rw [e₀]
    set V₀ := signs _
    obtain ⟨L₁, e₁, h₁⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n)
      (L := (End.leg v 1, End.leg w 2) :: (End.leg v 2, End.leg w 1) :: (p₁, End.leg v 1) ::
        (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest)
      (M := (End.leg v 2, End.leg w 1) ::
        (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest)
      (a := p₁) (e := End.leg v 1) (b := End.leg w 2)
      (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega)
      (hp₁ 1).1 (by simp [leg_inj, hne.symm])
      (by simp [leg_inj, hne, (hp₂ 1).1.symm, (hq₁ 1).1.symm, (hq₂ 1).1.symm, (hR 1).1])
    obtain ⟨L₂, e₂, h₂⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n) (L := L₁)
      (M := (End.leg v 2, End.leg w 1) ::
        (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
      (a := p₁) (e := End.leg w 2) (b := q₂)
      (h₁.trans (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega))
      (hp₁ 2).2 (hq₂ 2).2 (by simp [leg_inj, hne.symm, (hp₂ 2).2.symm, (hq₁ 2).2.symm, (hR 2).2])
    obtain ⟨L₃, e₃, h₃⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n) (L := L₂)
      (M := (p₁, q₂) :: (End.leg w 1, q₁) :: rest)
      (a := p₂) (e := End.leg v 2) (b := End.leg w 1)
      (h₂.trans (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega))
      (hp₂ 2).1 (by simp [leg_inj, hne.symm])
      (by simp [leg_inj, hne, (hp₁ 2).1.symm, (hq₁ 2).1.symm, (hq₂ 2).1.symm, (hR 2).1])
    obtain ⟨L₄, e₄, h₄⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n) (L := L₃)
      (M := (p₁, q₂) :: rest)
      (a := p₂) (e := End.leg w 1) (b := q₁)
      (h₃.trans (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega))
      (hp₂ 1).2 (hq₁ 1).2 (by simp [(hp₁ 1).2.symm, (hq₂ 1).2.symm, (hR 1).2])
    rw [e₁, e₂, e₃, e₄]
    have hL : ∀ u l, u ≠ v → u ≠ w → into ((End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) ::
        (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest) (End.leg u l) =
        into ((p₁, q₂) :: (p₂, q₁) :: rest) (End.leg u l) := fun u l h1 h2 => by
      simp only [into, List.map_cons, List.mem_cons, leg_inj, h1, h2, false_and, false_or]
      exact decide_eq_decide.2 or_left_comm
    refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
    · exact (signs_drop₂ hne hvN hwN hL hclean).symm
    · simp only [ofPairs, draw, mapEnds, setVertices, setStrands, strands_mk, List.map_map]
      exact ((h₄.trans (List.Perm.swap _ _ _)).symm.map _)

/-- The nets whose edge between `v` and `w` closes up an edge when it is unzipped. -/
theorem relisted_unzipLoop
    (hwf : WF ⟨k, fs, (End.leg v 0, End.leg w 0) :: (End.leg w 2, End.leg v 1) ::
      (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest, n⟩)
    (hv : fs.getD v true = true) (hw : fs.getD w true = false) :
    WF ⟨k, drop₂ fs v w, ((p₂, q₁) :: rest).map (Prod.map (shift₂ v w) (shift₂ v w)), n + 1⟩ ∧
      Relisted (graphUnary (Sum.inr (End.leg v 0))
          (draw ⟨k, fs, (End.leg v 0, End.leg w 0) :: (End.leg w 2, End.leg v 1) ::
            (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest, n⟩))
        (draw ⟨k, drop₂ fs v w, ((p₂, q₁) :: rest).map
          (Prod.map (shift₂ v w) (shift₂ v w)), n + 1⟩) := by
  have hb : ∀ u l, End.leg u l ∈ ports ((End.leg v 0, End.leg w 0) ::
      (End.leg w 2, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest) →
      u < fs.length := fun u l he => by
    rcases hwf.bound he with ⟨i, -, h⟩ | ⟨x, hx, l', h⟩
    · exact absurd h.symm (fun e => Sum.inl_ne_inr e)
    · exact (leg_inj.1 h).1 ▸ hx
  have hvN : v < fs.length := hb v 0 (by simp)
  have hwN : w < fs.length := hb w 0 (by simp)
  have hperm : ([End.leg v 0, End.leg v 1, End.leg v 2, End.leg w 0, End.leg w 1,
      End.leg w 2] ++ ports ((p₂, q₁) :: rest)).Perm
      (ports ((End.leg v 0, End.leg w 0) :: (End.leg w 2, End.leg v 1) ::
        (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [ports_cons, List.cons_append, List.nil_append, List.count_cons]
    omega
  obtain ⟨hn6, hn, hdis⟩ := List.nodup_append.1 (hperm.nodup_iff.2 hwf.nodup)
  have hne : v ≠ w := fun e => by
    subst e
    simp [List.nodup_cons] at hn6
  have hclean : ∀ e ∈ ports ((p₂, q₁) :: rest),
      ∀ l, e ≠ End.leg v l ∧ e ≠ End.leg w l := fun e he l =>
    ⟨fun h => hdis _ (by fin_cases l <;> simp) e he h.symm,
      fun h => hdis _ (by fin_cases l <;> simp) e he h.symm⟩
  have hp₂ := hclean p₂ (by simp)
  have hq₁ := hclean q₁ (by simp)
  have hR : ∀ l, End.leg v l ∉ ports rest ∧ End.leg w l ∉ ports rest := fun l =>
    ⟨fun h => (hclean _ (by simp [h]) l).1 rfl, fun h => (hclean _ (by simp [h]) l).2 rfl⟩
  have hR' : ∀ l, End.leg w l ∉ rest.map Prod.snd := fun l h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (hR l).2 (e ▸ mem_ports_snd hp)
  have e : ∀ L : List (End × End), ports (L.map (Prod.map (shift₂ v w) (shift₂ v w))) =
      (ports L).map (shift₂ v w) := fun L => by
    simp [ports, List.flatMap_map, List.map_flatMap]
  refine ⟨?_, ?_⟩
  · show (ports _).Perm _
    rw [length_drop₂ _ hne hvN hwN, e]
    exact perm_shift₂ hne hvN hwN (hperm.trans hwf)
  · have e₀ := graphUnary_unzip (k := k) (n := n)
      (L := (End.leg w 2, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
      hv hw hne hvN hwN (by simp) (by simp) (by simp) (by simp)
      (by simp [leg_inj, hne.symm, (hq₁ 1).2.symm, hR' 1])
      (by simp [leg_inj, hne.symm, (hq₁ 2).2.symm, hR' 2])
    simp only at e₀
    rw [e₀]
    set V₀ := signs _
    obtain ⟨L₁, e₁, h₁⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n)
      (L := (End.leg v 1, End.leg w 2) :: (End.leg v 2, End.leg w 1) ::
        (End.leg w 2, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
      (M := (End.leg v 2, End.leg w 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
      (a := End.leg w 2) (e := End.leg v 1) (b := End.leg w 2)
      (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega)
      (by simp [leg_inj, hne.symm]) (by simp [leg_inj, hne.symm])
      (by simp [leg_inj, hne, (hp₂ 1).1.symm, (hq₁ 1).1.symm, (hR 1).1])
    obtain ⟨L₂, e₂, h₂⟩ := fuse_ofPairs_self (k := k) (vs := V₀) (n := n) (L := L₁)
      (M := (End.leg v 2, End.leg w 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
      (e := End.leg w 2) h₁
      (by simp [leg_inj, hne.symm, (hp₂ 2).2.symm, (hq₁ 2).2.symm, (hR 2).2])
    obtain ⟨L₃, e₃, h₃⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n + 1) (L := L₂)
      (M := (End.leg w 1, q₁) :: rest)
      (a := p₂) (e := End.leg v 2) (b := End.leg w 1)
      (h₂.trans (by rw [List.perm_iff_count]; intro x; simp only [List.count_cons]; omega))
      (hp₂ 2).1 (by simp [leg_inj, hne.symm])
      (by simp [leg_inj, hne, (hq₁ 2).1.symm, (hR 2).1])
    obtain ⟨L₄, e₄, h₄⟩ := fuse_ofPairs (k := k) (vs := V₀) (n := n + 1) (L := L₃)
      (M := rest) (a := p₂) (e := End.leg w 1) (b := q₁)
      h₃ (hp₂ 1).2 (hq₁ 1).2 (hR 1).2
    rw [e₁, e₂, e₃, e₄]
    have hL : ∀ u l, u ≠ v → u ≠ w → into ((End.leg v 0, End.leg w 0) ::
        (End.leg w 2, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest)
          (End.leg u l) = into ((p₂, q₁) :: rest) (End.leg u l) := fun u l h1 h2 => by
      simp only [into, List.map_cons, List.mem_cons, leg_inj, h1, h2, false_and, false_or]
    refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
    · exact (signs_drop₂ hne hvN hwN hL hclean).symm
    · simp only [ofPairs, draw, mapEnds, setVertices, setStrands, strands_mk, List.map_map]
      exact (h₄.symm.map _)

/-- **The unzip of nets.** -/
theorem Holds.unzip {P : Skeleton → Prop} (hP : Closed P)
    (hwf : WF ⟨k, fs, (End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
      (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest, n⟩)
    (hv : fs.getD v true = true) (hw : fs.getD w true = false)
    (h : Holds P ⟨k, fs, (End.leg v 0, End.leg w 0) :: (p₁, End.leg v 1) :: (p₂, End.leg v 2) ::
      (End.leg w 1, q₁) :: (End.leg w 2, q₂) :: rest, n⟩) :
    Holds P ⟨k, drop₂ fs v w,
      ((p₁, q₂) :: (p₂, q₁) :: rest).map (Prod.map (shift₂ v w) (shift₂ v w)), n⟩ :=
  have hr := relisted_unzip hwf hv hw
  hP.of_unary _ hwf.isGraph hr.2 hr.1.isGraph h

/-- **The unzip of nets that closes up an edge.** -/
theorem Holds.unzipLoop {P : Skeleton → Prop} (hP : Closed P)
    (hwf : WF ⟨k, fs, (End.leg v 0, End.leg w 0) :: (End.leg w 2, End.leg v 1) ::
      (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest, n⟩)
    (hv : fs.getD v true = true) (hw : fs.getD w true = false)
    (h : Holds P ⟨k, fs, (End.leg v 0, End.leg w 0) :: (End.leg w 2, End.leg v 1) ::
      (p₂, End.leg v 2) :: (End.leg w 1, q₁) :: rest, n⟩) :
    Holds P ⟨k, drop₂ fs v w,
      ((p₂, q₁) :: rest).map (Prod.map (shift₂ v w) (shift₂ v w)), n + 1⟩ :=
  have hr := relisted_unzipLoop hwf hv hw
  hP.of_unary _ hwf.isGraph hr.2 hr.1.isGraph h

end

end Net

end SKTG

end WFoamB
