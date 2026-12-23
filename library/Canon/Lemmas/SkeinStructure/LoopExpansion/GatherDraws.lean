/-
The diagram of a gathered tangle and the component of its ring.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingComponent
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherTangle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsRing
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Walk

/-!
# The diagram of a gathered tangle

A gathered tangle is drawn by a diagram with the levels of one ring at the left of a bundle
between levels of the other strands.  The component that the gathered tangle has as its ring is
in the diagram the component of these levels: on levels that cut the word at the same place the
points at one place lie on one component, as curls added there and taken away show.

## Main statements

* `SkeinStructure.LoopExpansion.eq_of_isPointAt_of_isWordIn`: the components at one
  place of two levels that cut the word at the same place.
* `SkeinStructure.LoopExpansion.exists_draws_gathered`: the diagram, with the component of the
  ring.
-/

open Set Autonomous.WordCat TangleB TangleB.RibbonCat
open Kontsevich (Level leftComb leftNormed)
open Kontsevich.Plat (IsPointAt WordEq wordEq_twist_add exists_perm_of_ofWord_eq)

namespace SkeinStructure.LoopExpansion

variable {k : ℕ}

/-- The number of pieces other than vertical strands of a level. -/
def pieceCount : Level.Shape → ℕ
  | .move .. => 0
  | _ => 1

/-- Levels that draw have as many pieces as slabs. -/
theorem DrawsLevels.sum_pieceCount {ls : List Level.Shape} {ss : List (Slab RibbonCat.sig)}
    {Y X : List Bool} (h : DrawsLevels ls ss Y X) : (ls.map pieceCount).sum = ss.length := by
  induction h with
  | nil => rfl
  | @cons l o ls ss Y Z X h _ ih =>
    rw [List.map_cons, List.sum_cons, List.length_append, ih]
    congr 1
    have hrow := h.row_eq
    cases o with
    | none =>
      simp only [Option.elim_none] at hrow
      have hid : ∀ e ∈ l.row, e = Diagram.Elementary.id := fun e he =>
        List.eq_of_mem_replicate (hrow ▸ he)
      cases l with
      | crossing pos t i => cases pos <;> simp [Level.Shape.row, or_imp] at hid
      | cap t i => simp [Level.Shape.row, or_imp] at hid
      | cup t i => simp [Level.Shape.row, or_imp] at hid
      | move => rfl
    | some s =>
      simp only [Option.elim_some, Kontsevich.CutWalk.slabRow] at hrow
      cases l with
      | @move rev t i A B C hi' =>
        rw [Level.Shape.row_move] at hrow
        have hmem : Kontsevich.CutWalk.piece s.gen ∈
            List.replicate (Level.Shape.move rev t i A B C (hi := hi')).width .id := by
          rw [hrow]
          simp
        have := List.eq_of_mem_replicate hmem
        revert this
        rcases s.gen with ⟨p, u, v⟩ | b | b
        · cases p <;> simp [Kontsevich.CutWalk.piece]
        · simp [Kontsevich.CutWalk.piece]
        · simp [Kontsevich.CutWalk.piece]
      | crossing => rfl
      | cap => rfl
      | cup => rfl

/-- A cut of a drawn tangle at a level of its diagram. -/
theorem exists_cut_of_draws {D : Kontsevich.ParenthesizedDiagram k} {T : TangleB 0 k}
    (hT : D.Draws T) {j i : ℕ} {c : Fin k} (hj : (j, i) ∈ D.walk c) :
    ∃ (ζ : ℝ) (w v : List (Slab RibbonCat.sig)) (l : List Bool), 0 < ζ ∧ ζ < T.height ∧
      T.IsLevelWord 0 T.width ζ l ∧ T.IsWordIn 0 T.width 0 ζ [] w ∧
      T.IsWordIn 0 T.width ζ T.height [] v ∧
      w.length = ((D.levels.drop j).map pieceCount).sum ∧ IsPointAt T ζ c i ∧ l = D.signs j := by
  have hMorse := isMorseWord_slabWord hT
  obtain ⟨z, hz, hout, hlev⟩ := hT
  have hjn : j < D.levels.length := (D.mem_cutPoints_iff.1 (D.mem_cutPoints_of_mem_walk hj)).1
  obtain ⟨hl, -, hpts⟩ := hlev ⟨j, hjn⟩
  have hpt : IsPointAt T (z j) c i := hpts c i hj
  obtain ⟨p, ⟨t, rfl⟩, hpz, -⟩ := id hpt
  have hbox := T.circle_mem_openBox c t
  set n := D.levels.length with hn
  have hanti : ∀ i ≤ n, z n ≤ z i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact ih.trans (hz j hj).le
  have hlow : ∀ d, d ≤ n → ∃ w, T.IsWordIn 0 T.width (z n - 1) (z (n - d)) [] w ∧
      w.length = ((D.levels.drop (n - d)).map pieceCount).sum := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨[], ⟨[], [], List.Pairwise.nil, by simp, .nil, rfl, fun y hy _ =>
        ⟨T.exists_isLevelWord_of_alone fun q hq hqz => ?_,
          fun _ h => absurd h List.not_mem_nil⟩⟩, by simp [hn]⟩
      have hc : q.1 ∈ T.carrier := by
        rw [carrier_eq_image_jets]
        exact ⟨q, hq, rfl⟩
      exact absurd (hqz ▸ (hout _ hc).1) (not_lt.2 hy.2)
    | succ d ih =>
      intro hd
      obtain ⟨w, hw, hwl⟩ := ih (Nat.le_of_succ_le hd)
      have hm : n - (d + 1) < n := by omega
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      obtain ⟨-, hwin, -⟩ := hlev ⟨n - (d + 1), hm⟩
      have hlt := hz (n - (d + 1)) hm
      rw [hsucc] at hwin hlt
      refine ⟨_, hw.append ((sub_one_lt (z n)).le.trans (hanti _ (by omega))) hlt.le hwin, ?_⟩
      rw [List.drop_eq_getElem_cons hm, hsucc, List.map_cons, List.sum_cons, List.length_append,
        hwl, Nat.add_comm]
      congr 1
      simp only [Fin.getElem_fin]
      cases D.levels[n - (d + 1)] <;>
        simp [Kontsevich.ParenthesizedDiagram.slab, pieceCount]
  obtain ⟨w, hw, hwl⟩ := hlow (n - j) (Nat.sub_le _ _)
  rw [show n - (n - j) = j by omega] at hw hwl
  have hζ1 : z j < T.height := hpz ▸ hbox.2.2.2.2.2
  have hlo : T.IsWordIn 0 T.width 0 (z j) [] w := by
    refine hw.rewindow (fun p hp _ h2 => ⟨?_, h2⟩)
      (fun p hp _ h2 => ⟨((sub_one_lt _).trans (hout p hp).1).le, h2⟩)
      fun _ hm => absurd hm List.not_mem_nil
    rw [carrier_eq_image_jets] at hp
    obtain ⟨q, (⟨a, -⟩ | ⟨a, s, rfl⟩), rfl⟩ := hp
    · exact a.elim0
    · exact (T.circle_mem_openBox a s).2.2.2.2.1
  have hζ0 : 0 < z j := hpz ▸ hbox.2.2.2.2.1
  obtain ⟨w₁, w₂, -, h₁, h₂⟩ := IsWordIn.exists_split hMorse hζ0.le hζ1.le hl
    fun _ hm => absurd hm List.not_mem_nil
  exact ⟨z j, w, w₂, _, hζ0, hζ1, hl, hlo, h₂, hwl, hpt, rfl⟩

/-- **The components at one place of two levels that cut the word at the same place** are the
same: curls added on it at one level and taken away at the other leave the morphism. -/
theorem eq_of_isPointAt_of_isWordIn {T : TangleB 0 k} {w v : List (Slab RibbonCat.sig)}
    {l : List Bool} {ζ η : ℝ} {c u : Fin k} {i : ℕ} (hζ0 : 0 < ζ) (hζη : ζ < η)
    (hη1 : η < T.height) (hlζ : T.IsLevelWord 0 T.width ζ l)
    (hlη : T.IsLevelWord 0 T.width η l) (hloζ : T.IsWordIn 0 T.width 0 ζ [] w)
    (hloη : T.IsWordIn 0 T.width 0 η [] w) (hhiη : T.IsWordIn 0 T.width η T.height [] v)
    (hc : IsPointAt T ζ c i) (hu : IsPointAt T η u i) : c = u := by
  by_contra hne
  obtain ⟨N, hN⟩ : ∃ N : ℤ, 2 * ∑ j, |boardNumber T (Sum.inr j)| < N := exists_int_gt _
  obtain ⟨w₁, w₂, he, hw₁, hmid⟩ := hloη.exists_split hζ0.le hζη.le hlζ
    fun _ hm => absurd hm List.not_mem_nil
  rw [hw₁.unique hloζ] at he
  obtain rfl : w₂ = [] := List.self_eq_append_right.1 he
  -- curls on the left at `ζ` and their inverse at `η`
  obtain ⟨t, ht⟩ := hc.exists_isMarkAt hlζ
  obtain ⟨L, R, s, rfl, hlen, hm⟩ := ht N
  have hmh : (⟨Sum.inr c, t, N⟩ : Mark 0 k).height T = ζ := hm.2.2.1
  have h₁ : T.IsWordIn 0 T.width 0 η [⟨Sum.inr c, t, N⟩] (w ++ twistSlabs N s L R) := by
    have h := IsWordIn.insert_mark (a' := 0) (b' := η) (m := ⟨Sum.inr c, t, N⟩)
      (by rw [hmh]; exact hζ0) (by rw [hmh]; exact hζη) (by rw [hmh]; exact hloζ)
      (by rw [hmh]; exact hmid) (by rw [hmh]; exact hm)
    simpa using h
  obtain ⟨t', ht'⟩ := hu.exists_isMarkAt hlη
  obtain ⟨L', R', s', hsplit', hlen', hm'⟩ := ht' (-N)
  obtain ⟨rfl, hsR⟩ := List.append_inj hsplit' (hlen.trans hlen'.symm)
  obtain ⟨rfl, rfl⟩ := List.cons.inj hsR
  have hmh' : (⟨Sum.inr u, t', -N⟩ : Mark 0 k).height T = η := hm'.2.2.1
  have hread : T.IsWordIn 0 T.width 0 T.height [⟨Sum.inr u, t', -N⟩, ⟨Sum.inr c, t, N⟩]
      (w ++ twistSlabs N s L R ++ (twistSlabs (-N) s L R ++ v)) := by
    refine IsWordIn.insert_mark (by rw [hmh']; exact hζ0.trans hζη) (by rw [hmh']; exact hη1)
      (by rw [hmh']; exact h₁) ?_ (by rw [hmh']; exact hm')
    rw [hmh']
    refine (IsWordIn.congr_marks fun m hm hmem => ?_).2 hhiη
    rw [List.mem_singleton.1 hm, hmh] at hmem
    exact hmem.1.not_gt hζη
  have hplain : T.IsWordIn 0 T.width 0 T.height [] (w ++ v) :=
    hloη.append (hζ0.trans hζη).le hη1.le hhiη
  have hnil : ∀ b, T.faceWord b = [] := fun b => TangleB.faceWord_of_no_arcs _ b
  have hbot : T.IsLevelWord 0 T.width 0 [] := by
    have := IsMorseWord.isLevelWord_botWord hplain
    rwa [show T.botWord = [] from hnil false] at this
  have htop : T.IsLevelWord 0 T.width T.height [] := by
    have := IsMorseWord.isLevelWord_topWord hplain
    rwa [show T.topWord = [] from hnil true] at this
  have hpw := hloη.isPath (hζ0.trans hζη).le le_rfl hη1.le hbot hlη
  have hpv := hhiη.isPath hη1.le (hζ0.trans hζη).le le_rfl hlη htop
  have e : WordEq [] [] (w ++ v) (w ++ twistSlabs N s L R ++ (twistSlabs (-N) s L R ++ v)) := by
    have h := (WordEq.append_left hpw ((wordEq_twist_add N (-N) s L R).append_right
      (show IsPath (S := sig) (L ++ s :: R) v [] from hpv))).symm
    simpa [twistSlabs, List.append_assoc] using h
  obtain ⟨hp, hp', he'⟩ := e
  have hnd : [(⟨Sum.inr u, t', -N⟩ : Mark 0 k), ⟨Sum.inr c, t, N⟩].Nodup := by
    simp [Ne.symm hne]
  obtain ⟨τ, hτ, -⟩ := exists_perm_of_ofWord_eq List.nodup_nil hnd hplain hread hp hp' he'
  have h := hτ (τ.symm c)
  rw [Equiv.apply_symm_apply, markSum_cons, markSum_cons] at h
  simp only [markSum, List.filter_nil, List.map_nil, List.sum_nil, Sum.inr.injEq, Ne.symm hne,
    if_false, if_true, add_zero, zero_add, Int.cast_zero] at h
  have b1 := Finset.single_le_sum (f := fun j => |boardNumber T (Sum.inr j)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ c)
  have b2 := Finset.single_le_sum (f := fun j => |boardNumber T (Sum.inr j)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ (τ.symm c))
  linarith [neg_abs_le (boardNumber T (Sum.inr c)),
      le_abs_self (boardNumber T (Sum.inr (τ.symm c)))]

/-- **The diagram of a gathered tangle.**  It has the levels of one ring at the left of the bundle
between left-normed levels, the component of the ring is the one through the left leg of its
minimum, and this leg is directed as the word says. -/
theorem exists_draws_gathered {T : TangleB 0 k} {o : Bool} {P R : List Bool} (hP : P ≠ [])
    {H G : List (Slab RibbonCat.sig)} (hH : IsPath [] H (P ++ R)) (hG : IsPath (P ++ R) G [])
    (hT : T.IsMorseWord ((H ++ [⟨[], .cup (!o), P ++ R⟩]) ++
      ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G)))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < T.height)
    (hlo : T.IsWordIn 0 T.width 0 η [] (H ++ [⟨[], .cup (!o), P ++ R⟩]))
    (hhi : T.IsWordIn 0 T.width η T.height []
      ((windingWord o P R).map (Slab.addLeft [!o]) ++ ⟨[], .cap o, P ++ R⟩ :: G))
    {u : Fin k} (hu : IsPointAt T η u 0) :
    ∃ (D : Kontsevich.ParenthesizedDiagram k) (up down : List Level.Shape),
      D.Draws T ∧
      D.levels = up ++ (ringBundleLeftShapes true (leftComb (P.length - 1)) (leftComb R.length) 0
        (FreeMagma.length_pos _) ++ down) ∧
      DrawsLevels up G.reverse [] (P ++ R) ∧ DrawsLevels down H.reverse (P ++ R) [] ∧
      IsChain 1 up (leftNormed (P ++ R).length) ∧
      IsChain (leftNormed (P ++ R).length) down 1 ∧
      (∀ y, y ∈ D.walk u ↔ IsRingPlace up.length (ringBundleLeftMiddle true
        (leftComb (P.length - 1)) (leftComb R.length) 0 (FreeMagma.length_pos _)) y) ∧
      D.isUp (up.length + 1, 0) = o := by
  obtain ⟨D, up, down, hD, hlevels, hup, hdown, hcup, hcdown⟩ :=
    exists_draws_ringBundle hP hH hG hT
  refine ⟨D, up, down, hD, hlevels, hup, hdown, hcup, hcdown, ?_⟩
  set ls := ringBundleLeftMiddle true (leftComb (P.length - 1)) (leftComb R.length) 0
    (FreeMagma.length_pos _) with hls
  have hl' := hlevels
  rw [ringBundleLeftShapes, ← hls] at hl'
  have hlen : up.length + ls.length + 1 < D.levels.length := by
    rw [hl']
    simp only [List.length_append, List.length_cons]
    omega
  -- the component of the levels of the ring
  obtain ⟨c, hc⟩ : ∃ c, (up.length + 1, 0) ∈ D.walk c := by
    refine ⟨D.componentOf ⟨(up.length + 1, 0), D.mem_cutPoints_iff.2 ⟨by omega, ?_⟩⟩,
      (D.componentOf_eq_iff _ _).1 rfl⟩
    rw [← D.chained.below_eq (by omega : up.length < D.levels.length)]
    simp only [hl', List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.cons_append,
      List.getElem_cons_zero]
    rw [(Level.Shape.width_cap _ _ _).2]
    exact Nat.succ_pos _
  have hwalk := mem_walk_ringBundleLeft_iff hlevels hc
  -- the cut above the minimum
  have hj : (up.length + 1 + ls.length, 0) ∈ D.walk c :=
    (hwalk _).2 ⟨ls.length, le_rfl, rfl, Or.inl rfl⟩
  obtain ⟨ζ, w, v, l, hζ0, hζ1, hlζ, hwlo, hwhi, hwlen, hpt, hsgn⟩ := exists_cut_of_draws hD hj
  suffices hcu : c = u ∧ D.isUp (up.length + 1 + ls.length, 0) = o by
    refine ⟨hcu.1 ▸ hwalk, ?_⟩
    -- the left leg of the ring keeps its place through the ring
    obtain ⟨a, ha⟩ : ∃ a : D.Strand, a.1 = (up.length + 1, 0) :=
      ⟨⟨_, D.mem_cutPoints_of_mem_walk hc⟩, rfl⟩
    have hstay : ∀ x (hx : x < up.length + 1 + ls.length), up.length + 1 ≤ x →
        ¬ (D.levels[x]'(by omega)).IsCupEnd 0 ∧ (D.levels[x]'(by omega)).thru 0 = 0 := by
      intro x hx hx'
      obtain ⟨d, rfl⟩ : ∃ d, x = up.length + 1 + d := ⟨x - (up.length + 1), by omega⟩
      have hfix := fixesFirst_of_mem_ringBundleLeftMiddle true
        (leftComb (P.length - 1)) (leftComb R.length) (i := 0) (FreeMagma.length_pos _)
      rw [← hls] at hfix
      obtain ⟨-, h0, hne⟩ := hfix _ (List.getElem_mem (show d < ls.length by omega))
      simp only [hl']
      rw [List.getElem_append_right (by omega)]
      simp only [show up.length + 1 + d - up.length = d + 1 by omega, List.cons_append,
        List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      exact ⟨(hne 0).1, h0⟩
    obtain ⟨b, hb, he⟩ := exists_edge_eq_of_thru D (fun _ => 0)
      (a := up.length + 1) (b := up.length + 1 + ls.length) (by omega) (by omega) hstay (s := a) ha
    rw [← hcu.2, ← ha, D.isUp_eq_isUp_edge, ← he, ← D.isUp_eq_isUp_edge, hb]
  have hcount : w.length = (H ++ [(⟨[], .cup (!o), P ++ R⟩ : Slab RibbonCat.sig)]).length := by
    rw [hwlen, hl', List.drop_append, List.drop_of_length_le (by omega),
      List.nil_append, show up.length + 1 + ls.length - up.length = ls.length + 1 by omega,
      List.cons_append, List.drop_succ_cons, List.append_assoc, List.drop_left, List.map_append,
      List.sum_append, DrawsLevels.sum_pieceCount hdown]
    simp [pieceCount]
    omega
  obtain ⟨w₁, w₂, he, h₁, h₂⟩ := IsWordIn.exists_split hT hζ0.le hζ1.le hlζ
    fun _ hm => absurd hm List.not_mem_nil
  rw [h₁.unique hwlo] at he
  obtain ⟨rfl, rfl⟩ := List.append_inj he.symm hcount
  obtain ⟨lη, hlη⟩ := hhi.exists_isLevelWord_left hη1.le
  have hbot : T.IsLevelWord 0 T.width 0 [] := by
    have := IsMorseWord.isLevelWord_botWord hT
    rwa [show T.botWord = [] from TangleB.faceWord_of_no_arcs _ false] at this
  have hpath : IsPath (S := sig) [] (H ++ [⟨[], .cup (!o), P ++ R⟩]) ((!o) :: o :: (P ++ R)) :=
    hH.append ⟨by simp [Slab.src, Gen.dom], by cases o <;> simp [IsPath, Slab.tgt, Gen.cod, sig]⟩
  obtain rfl : l = (!o) :: o :: (P ++ R) :=
    isPath_tgt_unique (hwlo.isPath hζ0.le le_rfl hζ1.le hbot hlζ) hpath
  obtain rfl : lη = (!o) :: o :: (P ++ R) :=
    isPath_tgt_unique (hlo.isPath hη0.le le_rfl hη1.le hbot hlη) hpath
  refine ⟨?_, ?_⟩
  swap
  · have h := congrArg (fun w : List Bool => (w.map not).getD 0 false) hsgn
    simpa [Kontsevich.ParenthesizedDiagram.signs, Kontsevich.ParenthesizedDiagram.isUp,
      List.map_map, Function.comp_def] using h.symm
  rcases lt_trichotomy ζ η with h | rfl | h
  · exact eq_of_isPointAt_of_isWordIn hζ0 h hη1 hlζ hlη hwlo hlo hhi hpt hu
  · obtain ⟨p, ⟨t, rfl⟩, hpz, hpn⟩ := hpt
    obtain ⟨q, ⟨s, rfl⟩, hqz, hqn⟩ := hu
    have hmem : ∀ a r, T.circle a r ∈ T.carrier := fun a r => by
      rw [carrier_eq_image_jets]
      exact ⟨_, Or.inr ⟨a, r, rfl⟩, rfl⟩
    have hpq := Kontsevich.Plat.eq_of_ncard_left_eq hlζ (hmem c t) (hmem u s) hpz hqz
      (hpn.trans hqn.symm)
    obtain ⟨t', ht', et⟩ := (T.circle_periodic c).exists_mem_Ico₀ zero_lt_one t
    obtain ⟨s', hs', es⟩ := (T.circle_periodic u).exists_mem_Ico₀ zero_lt_one s
    exact (T.circle_injective c u t' ht' s' hs' (by rw [← et, ← es, hpq])).1
  · exact (eq_of_isPointAt_of_isWordIn hη0 h hζ1 hlη hlζ hlo hwlo h₂ hu hpt).symm

end SkeinStructure.LoopExpansion
