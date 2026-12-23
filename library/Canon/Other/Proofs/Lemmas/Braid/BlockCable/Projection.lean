import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Successor
import Canon.Other.Proofs.Lemmas.Knot.Cable.Projection

/-!
# The cable of a closed word is the closure of its block cable

A link on which the blackboard cable of a closed word is drawn is a projection of the closed block
cable, the position in place `i` of the block of `p` lying on the parallel of the component of `p`
that is `i`-th from the other side of its block.

## Main results

* `Canon.BraidWord.exists_isProjectionVia_blockCable`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula LinkDiagram

variable {n : ℕ}

private theorem topOf_cons_succ (a : Fin (n - 1) × Bool) (w : BraidWord n) (k : ℕ) :
    topOf (a :: w) (k + 1) = Equiv.swap (left a.1) (right a.1) ∘ topOf w k := by
  funext p
  show toPerm (ofWord (a :: w.take k : BraidWord n)) p = _
  rw [toPerm_ofWord_cons]
  rfl

private theorem topOf_zero_eq (w : BraidWord n) : topOf w 0 = id := funext fun _ => topOf_zero _

/-- The number of crossings in the grid of a crossing. -/
def gridSize (w : BraidWord n) (s : Fin n → ℕ) (c : Fin w.length) : ℕ :=
  s (topOf w c (left (w.get c).1)) * s (topOf w c (right (w.get c).1))

theorem length_blockLetters : ∀ (w : BraidWord n) (s : Fin n → ℕ),
    (blockLetters w s).length = ∑ c : Fin w.length, gridSize w s c
  | [], _ => rfl
  | a :: w, s => by
    rw [blockLetters_cons, List.length_append, length_blockGrid, length_blockLetters w]
    refine Eq.trans ?_ (Fin.sum_univ_succ (fun c => gridSize (a :: w) s c)).symm
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c _ => ?_)
    · simp [gridSize, topOf_zero_eq]
    · simp [gridSize, topOf_cons_succ]

/-- The crossings of the block cable split at the grid of a crossing. -/
theorem blockLetters_split (w : BraidWord n) (s : Fin n → ℕ) (c : Fin w.length) :
    ∃ post, blockLetters w s =
      blockLetters (w.take c) s ++ (blockGrid (s ∘ topOf w c) (w.get c) ++ post) := by
  refine ⟨blockLetters (w.drop (c + 1))
    ((s ∘ topOf w c) ∘ Equiv.swap (left (w.get c).1) (right (w.get c).1)), ?_⟩
  conv_lhs => rw [← List.take_append_drop c w, List.drop_eq_getElem_cons c.isLt]
  rw [blockLetters_append, blockLetters_cons]
  rfl

/-- The crossings in the grid of a crossing on one parallel. -/
theorem blockRun_eq : ∀ (w : BraidWord n) (s : Fin n → ℕ) (o i : ℕ) (c : Fin w.length) (b : Bool),
    blockRun w s o i (c, b) =
      if b = (w.get c).2 then (List.range (s (topOf w c (left (w.get c).1)))).map fun m =>
        (o + (blockLetters (w.take c) s).length +
          (m * s (topOf w c (right (w.get c).1)) + i), b)
      else (List.range (s (topOf w c (right (w.get c).1)))).map fun k =>
        (o + (blockLetters (w.take c) s).length +
          ((s (topOf w c (left (w.get c).1)) - 1 - i) * s (topOf w c (right (w.get c).1)) + k), b)
  | a :: w, s, o, i, ⟨0, _⟩, b => by
    simp [blockRun, topOf_zero_eq]
  | a :: w, s, o, i, ⟨c + 1, hc⟩, b => by
    rw [show blockRun (a :: w) s o i (((⟨c + 1, hc⟩ : Fin (a :: w).length) : ℕ), b) =
      blockRun w (s ∘ Equiv.swap (left a.1) (right a.1)) (o + (blockGrid s a).length) i (c, b)
      from rfl]
    refine (blockRun_eq w _ _ i ⟨c, Nat.lt_of_succ_lt_succ hc⟩ b).trans ?_
    simp [topOf_cons_succ, blockLetters_cons, List.take_succ_cons, Nat.add_assoc]

private theorem natPerm_natLetters_symm (w : BraidWord n) (p : Fin n) :
    bottomPos (natLetters w) p = ((toPerm (ofWord w)).symm p : ℕ) := by
  rw [bottomPos, Equiv.symm_apply_eq, ← toPerm_ofWord_eq, Equiv.apply_symm_apply]

/-- The cable of a closed word drawn on a link makes the link a projection of the closed block
cable, with the positions on the parallels of their blocks and the copies of each crossing in its
grid, those of the first parallel of the lower strand at a positive crossing first. -/
theorem exists_isProjectionVia_blockCable {w : BraidWord n} {L M : Link}
    (W : w.closureDiagram.Drawing L) {f : Fin n → Fin L.numComponents}
    (hf : w.LabelsPositions L W.strand f) {j : w.closureDiagram.Component → ℕ}
    {s : Fin n → ℕ} (hs : ∀ p, s p = j (W.componentEquiv.symm (f p)))
    (eM : W.Parallels j ≃ Fin M.numComponents) (V : (w.closureDiagram.cable j).Visits M)
    (hV : ∀ x, (V.strand x).1 = eM (W.parallelOf (w.closureDiagram.cableVisitAt j x))) :
    ∃ strand, (w.blockCable s).closureDiagram.IsProjectionVia M strand ∧
      (w.blockCable s).LabelsPositions M strand (fun P => eM ⟨f (finSigmaFinEquiv.symm P).1,
        Fin.cast (hs _) (finSigmaFinEquiv.symm P).2.rev⟩) ∧
      ∀ c, ∃ g : w.closureDiagram.CableCrossing j,
        (∀ b, strand (c, b) = V.strand (w.closureDiagram.cableNumbering j g, b)) ∧
        (blockLetters (w.take g.1) s).length ≤ (c : ℕ) ∧
        (c : ℕ) < (blockLetters (w.take g.1) s).length + gridSize w s g.1 ∧
        ((w.get g.1).2 = true → (g.2.1 : ℕ) = 0 → (c : ℕ) <
          (blockLetters (w.take g.1) s).length + s (topOf w g.1 (right (w.get g.1).1))) := by
  classical
  set v := w.blockCable s with hvdef
  have hproj : w.closureDiagram.IsProjectionVia L W.strand := ⟨W.injective, W.mem_range,
    fun c => ⟨W.meets c, W.higher c, W.positive c⟩, W.next, W.free⟩
  -- the sizes of the blocks follow the strands
  let top : Fin w.closureDiagram.numCrossings × Bool → Fin n := fun x =>
    topOf w x.1 (w.slotPos (x.1, w.closureDiagram.inSlot x.1 x.2))
  have htop : ∀ x, (W.strand x).1 = f (top x) := fun x =>
    ((component_inSlot x.1 x.2).symm.trans
      (hf.component_eq_slotTop hproj (x.1, w.closureDiagram.inSlot x.1 x.2))).trans
        (congrArg f (slotTop_inSlot x.1 x.2))
  have hcopies : ∀ x, w.closureDiagram.strandCopies j x = s (top x) := fun x => by
    rw [hs, W.strandCopies_eq, htop]
  have hπ : ∀ p, f (toPerm (ofWord w) p) = f p := fun p =>
    (hf.apply_eq_iff hproj _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hsπ : s ∘ toPerm (ofWord w) = s := funext fun p => by
    rw [Function.comp_apply, hs, hs, hπ]
  let A : Fin w.length → ℕ := fun c => s (topOf w c (left (w.get c).1))
  let B : Fin w.length → ℕ := fun c => s (topOf w c (right (w.get c).1))
  have htopAB : ∀ c b,
      w.closureDiagram.strandCopies j (c, b) = if b = (w.get c).2 then B c else A c := by
    intro c b
    rw [hcopies]
    simp only [top, A, B]
    erw [slotPos_inSlot_eq_ite]
    split_ifs <;> rfl
  -- the crossings
  let base : Fin w.length → ℕ := fun c => (blockLetters (w.take c) s).length
  let ψ : w.closureDiagram.CableCrossing j → ℕ := fun g => base g.1 +
    if (w.get g.1).2 then (g.2.1 : ℕ) * B g.1 + (B g.1 - 1 - g.2.2)
    else (g.2.2 : ℕ) * B g.1 + (B g.1 - 1 - g.2.1)
  have hlo : ∀ g : w.closureDiagram.CableCrossing j,
      (g.2.1 : ℕ) < (if (w.get g.1).2 then A g.1 else B g.1) ∧
      (g.2.2 : ℕ) < (if (w.get g.1).2 then B g.1 else A g.1) := by
    intro g
    have h₁ := g.2.1.isLt.trans_le (htopAB g.1 false).le
    have h₂ := g.2.2.isLt.trans_le (htopAB g.1 true).le
    cases h : (w.get g.1).2 <;> simp only [h, Bool.false_eq_true, if_false, if_true] at h₁ h₂ ⊢ <;>
      exact ⟨h₁, h₂⟩
  have hψ : ∀ g, base g.1 ≤ ψ g ∧ ψ g < base g.1 + gridSize w s g.1 := by
    intro g
    obtain ⟨h₁, h₂⟩ := hlo g
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
    show _ < A g.1 * B g.1
    cases h : (w.get g.1).2 <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] at h₁ h₂ ⊢
    · calc _ < (g.2.2 : ℕ) * B g.1 + B g.1 := by omega
        _ = ((g.2.2 : ℕ) + 1) * B g.1 := by ring
        _ ≤ A g.1 * B g.1 := Nat.mul_le_mul_right _ h₂
    · calc _ < (g.2.1 : ℕ) * B g.1 + B g.1 := by omega
        _ = ((g.2.1 : ℕ) + 1) * B g.1 := by ring
        _ ≤ A g.1 * B g.1 := Nat.mul_le_mul_right _ h₁
  have hbase : ∀ c d : Fin w.length, c < d → base c + gridSize w s c ≤ base d := by
    intro c d hcd
    have hc : (c : ℕ) < (w.take d).length := by
      rw [List.length_take]; exact lt_min (Fin.lt_def.1 hcd) c.isLt
    obtain ⟨post, h⟩ := blockLetters_split (w.take d) s ⟨c, hc⟩
    have h' := congrArg List.length h
    have hle : (c : ℕ) ≤ d := (Fin.lt_def.1 hcd).le
    have htake : (w.take d).take c = w.take c := by rw [List.take_take, min_eq_left hle]
    have htop' : topOf (w.take d) c = topOf w c := by
      unfold topOf; rw [htake]
    have hget : (w.take d).get ⟨c, hc⟩ = w.get c := by simp [List.getElem_take]
    simp only [List.length_append, length_blockGrid, htake, htop', hget, Function.comp_apply] at h'
    show (blockLetters (w.take c) s).length + _ ≤ (blockLetters (w.take d) s).length
    rw [h']
    simp only [gridSize]
    omega
  have hinj : Function.Injective ψ := by
    intro g g' h
    have hc : g.1 = g'.1 := by
      rcases lt_trichotomy g.1 g'.1 with e | e | e
      · have := hbase _ _ e; have := hψ g; have := hψ g'; omega
      · exact e
      · have := hbase _ _ e; have := hψ g; have := hψ g'; omega
    obtain ⟨c, lo, up⟩ := g
    obtain ⟨c', lo', up'⟩ := g'
    obtain rfl : c = c' := hc
    obtain ⟨h₁, h₂⟩ := hlo ⟨c, lo, up⟩
    obtain ⟨h₃, h₄⟩ := hlo ⟨c, lo', up'⟩
    simp only [ψ, Nat.add_left_cancel_iff] at h
    simp only at h₁ h₂ h₃ h₄
    have key : ∀ {m m' r r' N : ℕ}, r < N → r' < N →
        m * N + (N - 1 - r) = m' * N + (N - 1 - r') → m = m' ∧ r = r' := by
      intro m m' r r' N hr hr' he
      have e₁ := congrArg (· / N) he
      simp only [Nat.mul_comm _ N, Nat.mul_add_div (show 0 < N by omega),
        Nat.div_eq_of_lt (show N - 1 - r < N by omega),
        Nat.div_eq_of_lt (show N - 1 - r' < N by omega), Nat.add_zero] at e₁
      subst e₁
      exact ⟨rfl, by omega⟩
    cases hb : (w.get c).2 <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true] at h h₁ h₂ h₃ h₄
    · obtain ⟨e₁, e₂⟩ := key h₁ h₃ h
      rw [Fin.ext e₁, Fin.ext e₂]
    · obtain ⟨e₁, e₂⟩ := key h₂ h₄ h
      rw [Fin.ext e₁, Fin.ext e₂]
  have hlenv : v.length = (blockLetters w s).length := by
    rw [← natLetters_blockCable w s]; simp [natLetters, hvdef]
  have hψlt : ∀ g, ψ g < v.length := fun g => by
    obtain ⟨post, h⟩ := blockLetters_split w s g.1
    rw [hlenv, h, List.length_append, List.length_append, length_blockGrid]
    exact (hψ g).2.trans_le (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  let e : w.closureDiagram.CableCrossing j ≃ Fin v.length :=
      Equiv.ofBijective (fun g => ⟨ψ g, hψlt g⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun g g' h => hinj (congrArg Fin.val h), ?_⟩
    rw [Fintype.card_fin, hlenv, length_blockLetters, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, htopAB, htopAB]
    cases h : (w.get c).2 <;> simp [A, B, gridSize, Nat.mul_comm, List.get_eq_getElem] <;> rfl
  have hsign : ∀ g, (v.get (e g)).2 = (w.get g.1).2 := by
    intro g
    obtain ⟨post, h⟩ := blockLetters_split w s g.1
    have h' : (natLetters v)[ψ g]? = (blockLetters w s)[ψ g]? := by
      rw [hvdef, natLetters_blockCable]
    rw [List.getElem?_eq_getElem (by simpa [natLetters] using hψlt g),
      natLetters_getElem v _ (hψlt g), h,
      List.getElem?_append_right (hψ g).1, List.getElem?_append_left (by
        rw [length_blockGrid]; have := hψ g; simp only [gridSize, base] at this; simp; omega)] at h'
    have hm := List.mem_of_getElem? h'.symm
    simp only [blockGrid, List.mem_map] at hm
    obtain ⟨_, ⟨i, -, rfl⟩, hi⟩ := hm
    exact (congrArg Prod.snd hi).symm
  -- visits
  let image : w.closureDiagram.CableVisit j → Fin v.length × Bool := fun a =>
    (e ((w.closureDiagram.cableVisitEquiv j).symm a).1,
        ((w.closureDiagram.cableVisitEquiv j).symm a).2)
  let place : w.closureDiagram.CableVisit j → ℕ := fun a => s (top a.1) - 1 - a.2.1
  have himage : Function.Surjective image := fun y => by
    refine ⟨w.closureDiagram.cableVisitEquiv j (e.symm y.1, y.2), ?_⟩
    simp [image]
  have hlenrun : ∀ (x : Fin w.length × Bool) (i : ℕ),
      (blockRun w s 0 i (w.natVisit x)).length = w.closureDiagram.crossedCopies j x := by
    rintro ⟨c, b⟩ i
    refine (congrArg List.length (blockRun_eq w s 0 i c b)).trans
      (Eq.trans ?_ (htopAB c (!b)).symm)
    cases b <;> cases h : (w.get c).2 <;> simp [A, B]
  have hrun : ∀ a : w.closureDiagram.CableVisit j,
      (blockRun w s 0 (place a) (w.natVisit a.1))[(a.2.2 : ℕ)]? = some (v.natVisit (image a)) := by
    intro a
    obtain ⟨⟨⟨c, lo, up⟩, b⟩, rfl⟩ := (w.closureDiagram.cableVisitEquiv j).surjective a
    have h₁ := hlo ⟨c, lo, up⟩
    have ht : ∀ b', s (top (c, b')) = if b' = (w.get c).2 then B c else A c :=
      fun b' => (hcopies _).symm.trans (htopAB c b')
    have hcross : ∀ {k : ℕ} (up' : Bool) (x : Fin k) (N : ℕ), k = N →
        (w.closureDiagram.crossingOrder c up' x : ℕ) =
        if (w.get c).2 = up' then (x : ℕ) else N - 1 - x := by
      rintro k up' x _ rfl
      by_cases h : (w.get c).2 = up'
      · rw [crossingOrder, if_pos (show w.closureDiagram.isPositive c = up' from h), if_pos h]
        rfl
      · rw [crossingOrder, if_neg (show ¬ w.closureDiagram.isPositive c = up' from h), if_neg h,
            Fin.revPerm_apply,
          Fin.val_rev]
        omega
    have hi : v.natVisit (image (w.closureDiagram.cableVisitEquiv j (⟨c, lo, up⟩, b))) =
        (ψ ⟨c, lo, up⟩, b) := by
      simp only [image, Equiv.symm_apply_apply]
      rfl
    rw [hi]
    cases b
    · show (blockRun w s 0 (s (top (c, false)) - 1 - lo) ((c : ℕ), false))[
        ((w.closureDiagram.crossingOrder c false up : Fin _) : ℕ)]? = _
      rw [hcross _ _ _ (htopAB c true), ht]
      erw [blockRun_eq]
      cases h : (w.get c).2 <;> simp only [h, ψ, base, A, B, Bool.false_eq_true, if_false, if_true]
        at h₁ ⊢ <;> simp <;> refine ⟨_, List.getElem?_range (by omega), ?_⟩ <;>
        first | exact Or.inl rfl | rw [Nat.sub_sub_self (by omega)]
    · show (blockRun w s 0 (s (top (c, true)) - 1 - up) ((c : ℕ), true))[
        ((w.closureDiagram.crossingOrder c true lo : Fin _) : ℕ)]? = _
      rw [hcross _ _ _ (htopAB c false), ht]
      erw [blockRun_eq]
      cases h : (w.get c).2 <;> simp only [h, ψ, base, A, B, Bool.false_eq_true, if_false, if_true]
        at h₁ ⊢ <;> simp <;> refine ⟨_, List.getElem?_range (by omega), ?_⟩ <;>
        first | exact Or.inl rfl | rw [Nat.sub_sub_self (by omega)]
  -- the lists of the strands
  have hlist : ∀ (p : Fin n) (i : ℕ), i < s p →
      strandVisits (natLetters v) 0 (blockStart s p + i) =
        (strandVisits (natLetters w) 0 p).flatMap (blockRun w s 0 i) := fun p i hi => by
    rw [hvdef, natLetters_blockCable, strandVisits_blockLetters w s 0 p i hi]
  have hplace : ∀ a, place a < s (top a.1) := fun a => by
    have := (a.2.1).isLt.trans_le (hcopies a.1).le
    simp only [place]
    omega
  have hsplit : ∀ a : w.closureDiagram.CableVisit j, ∃ pre post,
      strandVisits (natLetters w) 0 (top a.1 : ℕ) = pre ++ w.natVisit a.1 :: post :=
    fun a => List.mem_iff_append.1 (w.natVisit_mem_strandVisits a.1)
  have hmem : ∀ a, v.natVisit (image a) ∈
      strandVisits (natLetters v) 0 (blockStart s (top a.1) + place a) := fun a => by
    rw [hlist _ _ (hplace a), List.mem_flatMap]
    exact ⟨_, w.natVisit_mem_strandVisits a.1, List.mem_of_getElem? (hrun a)⟩
  have hfollow : ∀ a : w.closureDiagram.CableVisit j, v.followingVisits (image a) =
      (blockRun w s 0 (place a) (w.natVisit a.1)).drop (a.2.2 + 1) ++
        (w.followingVisits a.1).flatMap (blockRun w s 0 (place a)) := by
    intro a
    obtain ⟨pre, post, hpp⟩ := hsplit a
    set run := blockRun w s 0 (place a) (w.natVisit a.1) with hrundef
    have hpl : (a.2.2 : ℕ) < run.length := (hlenrun a.1 (place a)).symm ▸ a.2.2.isLt
    have hr : run = run.take a.2.2 ++ v.natVisit (image a) :: run.drop (a.2.2 + 1) := by
      have h := hrun a
      rw [List.getElem?_eq_getElem hpl, Option.some_inj] at h
      conv_lhs => rw [← List.take_append_drop a.2.2 run, List.drop_eq_getElem_cons hpl, h]
    have hbot : bottomPos (natLetters v) (blockStart s (top a.1) + place a) =
        blockStart s ((toPerm (ofWord w)).symm (top a.1)) + place a := by
      rw [hvdef, natLetters_blockCable, bottomPos_blockLetters w s _ _ (hplace a), hsπ]
    have hspq : s ((toPerm (ofWord w)).symm (top a.1)) = s (top a.1) := by
      conv_lhs => rw [← hsπ]
      simp
    rw [v.followingVisits_eq (x := image a)
        (p := blockStart s (top a.1) + place a)
        (pre := pre.flatMap (blockRun w s 0 (place a)) ++ run.take a.2.2)
        (post := run.drop (a.2.2 + 1) ++ post.flatMap (blockRun w s 0 (place a))) (by
          rw [hlist _ _ (hplace a), hpp, List.flatMap_append, List.flatMap_cons, ← hrundef]
          conv_lhs => rw [hr]
          simp [List.append_assoc]),
      hbot, hlist _ _ (hspq ▸ hplace a), ← natPerm_natLetters_symm, w.followingVisits_eq hpp,
      List.flatMap_append, List.append_assoc]
  have hnext : ∀ a,
      v.closureDiagram.nextVisit (image a) = image (w.closureDiagram.cableSuccessor j a) := by
    intro a
    obtain ⟨l, hl, -⟩ := v.followingVisits_eq_cons (image a)
    rw [hfollow] at hl
    refine v.natVisit_injective ?_
    by_cases h : (a.2.2 : ℕ) + 1 < w.closureDiagram.crossedCopies j a.1
    · have hsucc : w.closureDiagram.cableSuccessor j a = ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩ := dif_pos h
      have hg := hrun ⟨a.1, a.2.1, ⟨a.2.2 + 1, h⟩⟩
      rw [hsucc]
      rw [List.drop_eq_getElem_cons ((hlenrun a.1 (place a)).symm ▸ h), List.cons_append] at hl
      rw [List.getElem?_eq_getElem ((hlenrun a.1 (place a)).symm ▸ h), Option.some_inj] at hg
      exact ((List.cons.inj hl).1.symm).trans hg
    · rw [List.drop_eq_nil_of_le ((hlenrun a.1 (place a)).le.trans (not_lt.1 h)),
          List.nil_append] at hl
      set p₀ : {x // 0 < w.closureDiagram.crossedCopies j x} := ⟨a.1, a.2.2.pos⟩
      obtain ⟨hpos, hmin⟩ := returnTime_spec w.closureDiagram.nextVisit
          (fun x => 0 < w.closureDiagram.crossedCopies j x) p₀.2
      set t := returnTime w.closureDiagram.nextVisit
          (fun x => 0 < w.closureDiagram.crossedCopies j x) a.1
      have hempty : ∀ k, k < t → ∀ hk : k < (w.followingVisits a.1).length,
          blockRun w s 0 (place a) (w.followingVisits a.1)[k] = [] := fun k hk hk' => by
        refine (congrArg (blockRun w s 0 (place a)) (w.getElem_followingVisits k a.1 hk')).trans ?_
        refine List.eq_nil_of_length_eq_zero ((hlenrun _ _).trans ?_)
        exact Nat.eq_zero_of_not_pos (hmin k hk)
      have htlt : t < (w.followingVisits a.1).length := by
        by_contra hge
        have : (w.followingVisits a.1).flatMap (blockRun w s 0 (place a)) = [] := by
          refine List.flatMap_eq_nil_iff.2 fun y hy => ?_
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
          exact hempty k (by omega) hk
        rw [this] at hl
        simp at hl
      have hfirst : ((w.followingVisits a.1).take t).flatMap (blockRun w s 0 (place a)) = [] := by
        refine List.flatMap_eq_nil_iff.2 fun y hy => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
        rw [List.length_take] at hk
        rw [List.getElem_take]
        exact hempty k (by omega) (by omega)
      rw [← List.take_append_drop t (w.followingVisits a.1), List.flatMap_append, hfirst,
        List.nil_append, List.drop_eq_getElem_cons htlt, List.flatMap_cons] at hl
      erw [w.getElem_followingVisits] at hl
      have hsucc : w.closureDiagram.cableSuccessor j a = ⟨(w.closureDiagram.nextCrossed j p₀).1,
          Fin.cast (w.closureDiagram.strandCopies_nextCrossed j _).symm a.2.1,
          ⟨0, (w.closureDiagram.nextCrossed j p₀).2⟩⟩ := dif_neg h
      have hplace' : place (w.closureDiagram.cableSuccessor j a) = place a := by
        rw [hsucc]
        simp only [place, ← hcopies, Fin.val_cast, w.closureDiagram.strandCopies_nextCrossed j p₀]
        rfl
      have hg := hrun (w.closureDiagram.cableSuccessor j a)
      rw [hplace', hsucc] at hg
      rw [hsucc]
      rw [List.getElem?_eq_getElem ((hlenrun _ _).symm ▸ (w.closureDiagram.nextCrossed j p₀).2),
        Option.some_inj] at hg
      have hne : 0 < (blockRun w s 0 (place a)
          (w.natVisit (w.closureDiagram.nextVisit^[t + 1] a.1))).length :=
        Nat.lt_of_lt_of_eq hpos (hlenrun _ _).symm
      rw [show (blockRun w s 0 (place a) (w.natVisit (w.closureDiagram.nextVisit^[t + 1] a.1))) =
        _ :: (blockRun w s 0 (place a)
            (w.natVisit (w.closureDiagram.nextVisit^[t + 1] a.1))).drop 1 from
          List.drop_eq_getElem_cons (i := 0) hne, List.cons_append] at hl
      exact ((List.cons.inj hl).1.symm).trans hg
  -- the placing
  let back : Fin v.length × Bool → Fin (w.closureDiagram.cable j).numCrossings × Bool := fun y =>
    (w.closureDiagram.cableNumbering j (e.symm y.1), y.2)
  have hback : ∀ a, w.closureDiagram.cableVisitAt j (back (image a)) = a := fun a => by
    simp [back, image, cableVisitAt]
  let label : Fin (∑ p, s p) → Fin M.numComponents := fun P => eM ⟨f (finSigmaFinEquiv.symm P).1,
    Fin.cast (hs _) (finSigmaFinEquiv.symm P).2.rev⟩
  have hlabel : ∀ P Q, (finSigmaFinEquiv.symm P).1 = (finSigmaFinEquiv.symm Q).1 →
      label P = label Q → P = Q := by
    intro P Q hpq h
    have h2 := congrArg (fun x : W.Parallels j => (x.2 : ℕ)) (eM.injective h)
    simp only [Fin.val_cast, Fin.val_rev] at h2
    refine finSigmaFinEquiv.symm.injective ?_
    generalize finSigmaFinEquiv.symm P = x at hpq h2
    generalize finSigmaFinEquiv.symm Q = x' at hpq h2
    obtain ⟨p, i⟩ := x
    obtain ⟨p', i'⟩ := x'
    obtain rfl : p = p' := hpq
    dsimp only at h2
    have h₁ : (i : ℕ) < s p := i.isLt
    have h₂ : (i' : ℕ) < s p := i'.isLt
    exact congrArg _ (Fin.ext (by omega))
  have hcomp : ∀ y : Fin v.length × Bool, (V.strand (back y)).1 =
      label (topOf v y.1 (v.slotPos (y.1, v.closureDiagram.inSlot y.1 y.2))) := by
    intro y
    obtain ⟨a, rfl⟩ := himage y
    have hPlt : blockStart s (top a.1) + place a < ∑ p, s p :=
      (Nat.add_lt_add_left (hplace a) _).trans_le (add_le_sum s _)
    have hPa : finSigmaFinEquiv ⟨top a.1, ⟨place a, hplace a⟩⟩ =
        (⟨blockStart s (top a.1) + place a, hPlt⟩ : Fin (∑ p, s p)) :=
      Fin.ext (by rw [eq_blockStart_add, Equiv.symm_apply_apply])
    obtain ⟨_, hP⟩ := v.topOf_of_mem_strandVisits
      (p := (⟨blockStart s (top a.1) + place a, hPlt⟩ : Fin (∑ p, s p))) (hmem a)
    rw [hV, hback]
    erw [hP]
    rw [← hPa]
    refine congrArg eM ?_
    refine Drawing.parallels_ext ?_ ?_ <;> rw [Equiv.symm_apply_apply]
    · exact htop a.1
    · have := (a.2.1).isLt.trans_le (hcopies a.1).le
      simp only [Drawing.parallelOf, Fin.val_cast, Fin.val_rev, place]
      omega
  have huntouched : ∀ P : Fin (∑ p, s p), (∀ c, ¬ v.Touches c P) →
      toPerm (ofWord w) (finSigmaFinEquiv.symm P).1 = (finSigmaFinEquiv.symm P).1 ∧
        ∀ y, (V.strand (back y)).1 ≠ label P := by
    intro P hP
    set p := (finSigmaFinEquiv.symm P).1 with hp
    set i : Fin (s p) := (finSigmaFinEquiv.symm P).2 with hi
    have hval : (P : ℕ) = blockStart s p + i := eq_blockStart_add s P
    have hnil : strandVisits (natLetters v) 0 P = [] := by
      rcases hl : strandVisits (natLetters v) 0 P with _ | ⟨y, l⟩
      · rfl
      · obtain ⟨hy, -⟩ := v.topOf_of_mem_strandVisits (hl ▸ List.mem_cons_self)
        obtain ⟨k, hk, -, -, hpos, -, -⟩ := strandVisits_eq_cons hl
        have hk' : k < v.length := by simpa [natLetters] using hk
        rw [natLetters_getElem v k hk'] at hpos
        refine absurd ((BraidWord.touches_iff (c := ⟨k, hk'⟩)).2 ?_) (hP _)
        simp only [List.get_eq_getElem]
        split_ifs at hpos with hc
        · exact Or.inr hpos
        · exact Or.inl hpos
    have hbot := (strandVisits_eq_nil hnil).2
    rw [hval, hvdef, natLetters_blockCable, bottomPos_blockLetters w s p i i.isLt, hsπ,
      Nat.add_right_cancel_iff] at hbot
    have hsp : 0 < s p := i.pos
    have hspq : s ((toPerm (ofWord w)).symm p) = s p := by
      conv_lhs => rw [← hsπ]
      simp
    have hfix : (toPerm (ofWord w)).symm p = p := by
      rcases lt_trichotomy ((toPerm (ofWord w)).symm p) p with h | h | h
      · have := blockStart_add_le s h; omega
      · exact h
      · have := blockStart_add_le s h; omega
    have hfix' : toPerm (ofWord w) p = p := ((Equiv.symm_apply_eq _).1 hfix).symm
    refine ⟨hfix', fun y hy => ?_⟩
    rw [hcomp] at hy
    set Q := topOf v y.1 (v.slotPos (y.1, v.closureDiagram.inSlot y.1 y.2)) with hQ
    have h := eM.injective hy
    have hf' : f (finSigmaFinEquiv.symm Q).1 = f p := congrArg Sigma.fst h
    have hQp : (finSigmaFinEquiv.symm Q).1 = p :=
      (Equiv.Perm.SameCycle.eq_of_left ((hf.apply_eq_iff hproj _ _).1 hf'.symm) hfix').symm
    have hQP : Q = P := hlabel Q P hQp hy
    have := v.natVisit_mem_strandVisits y
    rw [← hQ, hQP, hnil] at this
    exact List.not_mem_nil this
  refine ⟨fun y => V.strand (back y), ⟨fun y y' h => ?_, fun x => ?_, fun c => ?_,
    fun c b => ?_, ?_⟩, ⟨fun c b hfirst => ?_, fun P hP Q hQ h => ?_, fun P hP y => ?_⟩,
    fun c => ⟨e.symm c, fun _ => rfl, ?_⟩⟩
  · have h' := V.injective h
    simp only [back, Prod.ext_iff] at h'
    exact Prod.ext (e.symm.injective ((w.closureDiagram.cableNumbering j).injective h'.1)) h'.2
  · rw [← V.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(e ((w.closureDiagram.cableNumbering j).symm y.1), y.2),
        congrArg V.strand (Prod.ext ?_ rfl)⟩
      show w.closureDiagram.cableNumbering j (e.symm (e _)) = _
      rw [e.symm_apply_apply]
      exact (w.closureDiagram.cableNumbering j).apply_symm_apply y.1
  · refine ⟨V.meets _, V.higher _, Iff.trans ?_ (V.positive _)⟩
    show (v.get c).2 = true ↔
      (w.get ((w.closureDiagram.cableNumbering j).symm
          (w.closureDiagram.cableNumbering j (e.symm c))).1).2 = true
    rw [Equiv.symm_apply_apply]
    conv_lhs => rw [← e.apply_symm_apply c, hsign]
  · obtain ⟨a, ha⟩ := himage (c, b)
    obtain ⟨c', b', hedge, hcomp', hδ⟩ := V.next (back (c, b)).1 b
    obtain ⟨y, hy, hsucc⟩ := cable_edge_outSlot j (back (c, b))
    have hy' : ((c', b') : Fin (w.closureDiagram.cable j).numCrossings × Bool) = y := by
      have h := congrArg (w.closureDiagram.cable j).visitOfSlot (hedge.symm.trans hy)
      rwa [(w.closureDiagram.cable j).visitOfSlot_inSlot,
          (w.closureDiagram.cable j).visitOfSlot_inSlot] at h
    have hn : back (v.closureDiagram.nextVisit (c, b)) = (c', b') := by
      rw [hy']
      refine cableVisitAt_injective j ?_
      refine ((congrArg (fun y => w.closureDiagram.cableVisitAt j (back y))
        ((congrArg _ ha.symm).trans (hnext a))).trans (hback _)).trans (Eq.trans ?_ hsucc.symm)
      exact congrArg _ ((hback a).symm.trans
        (congrArg (fun y => w.closureDiagram.cableVisitAt j (back y)) ha))
    refine ⟨_, _, v.closureDiagram.edge_outSlot c b, ?_⟩
    show (V.strand (back (v.closureDiagram.nextVisit (c, b)))).1 = _ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ k : ℤ, _ = (V.strand (back (v.closureDiagram.nextVisit (c, b)))).2 + k) ∧ _
    rw [hn]
    exact ⟨hcomp', hδ⟩
  · rw [card_free_positions]
    refine Nat.card_eq_of_bijective
      (fun P => ⟨label P.1, fun y => (huntouched P.1 (not_isTouched_iff.1 P.2)).2 y⟩)
      ⟨fun P Q h => ?_, fun i => ?_⟩
    · have h' := eM.injective (congrArg Subtype.val h)
      have hp := (huntouched P.1 (not_isTouched_iff.1 P.2)).1
      have hpq : (finSigmaFinEquiv.symm P.1).1 = (finSigmaFinEquiv.symm Q.1).1 :=
        Equiv.Perm.SameCycle.eq_of_left
          ((hf.apply_eq_iff hproj _ _).1 (congrArg Sigma.fst h')) hp
      exact Subtype.ext (hlabel _ _ hpq (congrArg Subtype.val h))
    · obtain ⟨i, hi⟩ := i
      obtain ⟨⟨m, k⟩, rfl⟩ := eM.surjective i
      obtain ⟨p, rfl⟩ := hf.surjective hproj m
      have hk : (k : ℕ) < s p := k.isLt.trans_le (hs p).ge
      set P := finSigmaFinEquiv ⟨p, (⟨k, hk⟩ : Fin (s p)).rev⟩ with hP
      have hlab : label P = eM ⟨f p, k⟩ :=
        (congrArg (fun x : Σ p, Fin (s p) => eM ⟨f x.1, Fin.cast (hs _) x.2.rev⟩)
          (finSigmaFinEquiv.symm_apply_apply _)).trans
            (congrArg eM (Drawing.parallels_ext rfl (by simp)))
      refine ⟨⟨P, fun ⟨c, hc⟩ => ?_⟩, Subtype.ext hlab⟩
      obtain ⟨d, hd⟩ := exists_isFirst ⟨c, hc⟩
      obtain ⟨b, hb⟩ := exists_inSlot d hd.1
      refine hi (d, b) ?_
      show (V.strand (back (d, b))).1 = _
      erw [hcomp, hb, hd.topOf_eq]
      exact hlab
  · show label _ = (V.strand (back (c, b))).1
    erw [hcomp]
    exact congrArg label (IsFirst.topOf_eq (w := v)
      (p := v.slotPos (c, v.closureDiagram.inSlot c b)) ⟨v.touches_slotPos _, hfirst⟩).symm
  · have h' := eM.injective h
    have hp := (huntouched P hP).1
    have hpq : (finSigmaFinEquiv.symm P).1 = (finSigmaFinEquiv.symm Q).1 :=
      Equiv.Perm.SameCycle.eq_of_left
        ((hf.apply_eq_iff hproj _ _).1 (congrArg Sigma.fst h')) hp
    exact hlabel _ _ hpq h
  · exact (huntouched P hP).2 y
  · have h : ψ (e.symm c) = (c : ℕ) := congrArg Fin.val (e.apply_symm_apply c)
    refine ⟨h ▸ (hψ (e.symm c)).1, h ▸ (hψ (e.symm c)).2, fun hp h0 => ?_⟩
    have hlt := (hlo (e.symm c)).2
    rw [hp, if_pos rfl] at hlt
    rw [← h]
    simp only [ψ, hp, if_true, h0, Nat.zero_mul, Nat.zero_add]
    exact Nat.add_lt_add_left (show B _ - 1 - _ < B _ by omega) _

end Canon.BraidWord

end
