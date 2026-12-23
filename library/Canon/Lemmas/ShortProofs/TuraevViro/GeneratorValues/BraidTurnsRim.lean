/-
The rims of the two pants in the paths of a braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TurnsRim

/-!
# The rims of the two pants of a braiding

A band whose spine is made of five paths of one length, two arcs from the outer marked point to
the two inner ones and the three circles, with the turns of a pair of pants, has the rim of pants.
The three circles and the three arcs of a braiding, with their orders among the darts of a spine,
are two pairs of pants: without the arc `5`, and without the arc `3`.  A band along either spine
has the rim of pants along the other paths.

## Main results

* `IsBandIn.exists_isPantsRim`: the rim of pants.
* `IsBraidTurns.exists_isPantsRim`: **the two rims.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet
open TensorCat

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ' : Set E}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t} {N : ℕ}
  {S : BandShape C Rm κ} {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {j : Rm → D} {disc : κ → F}

/-- **The rim of pants.**  The paths `p 0` and `p 1` are the arcs to the left and the right
marked point, `p 2`, `p 3`, `p 4` the left, right and outer circles, read backwards on the side of
the band. -/
theorem IsBandIn.exists_isPantsRim (h : IsBandIn S M o base Y Γ j disc)
    (p : Fin 5 → Fin (N + 1) → D)
    (hinj : Function.Injective fun x : Fin 5 × Fin (N + 1) × Bool =>
      cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1)))
    (hΓ : ∀ d, M.edge d ∈ Γ ↔ ∃ i a, d = p i a ∨ d = M.flip (p i a))
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ i < 2)
    (hinner : ∀ i (a : Fin N), IsNextIn M Γ (M.flip (p i a.castSucc)) (p i a.succ) ∧
      IsNextIn M Γ (p i a.succ) (M.flip (p i a.castSucc)))
    (hcircle : ∀ i, 2 ≤ i → IsNextIn M Γ (M.flip (p i (Fin.last N))) (p i 0))
    (hleft : IsNextIn M Γ (p 2 0) (M.flip (p 0 (Fin.last N))) ∧
      IsNextIn M Γ (M.flip (p 0 (Fin.last N))) (M.flip (p 2 (Fin.last N))))
    (hright : IsNextIn M Γ (p 3 0) (M.flip (p 1 (Fin.last N))) ∧
      IsNextIn M Γ (M.flip (p 1 (Fin.last N))) (M.flip (p 3 (Fin.last N))))
    (houter : IsNextIn M Γ (p 4 0) (p 1 0) ∧ IsNextIn M Γ (p 1 0) (p 0 0) ∧
      IsNextIn M Γ (p 0 0) (M.flip (p 4 (Fin.last N))))
    (hbase : ∀ i, 2 ≤ i → ∀ a, base.1 (M.face (M.flip (p i a))) = M.flip (p i a) →
      a = Fin.last N) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (A₁ A₂ CL CR CU : List Rm) (cL cR cU : κ),
      IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU ∧
      [A₁, A₂, CL, CR, CU].map (List.map j) = List.ofFn (fun i => List.ofFn (p i)) ∧
      (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) ∧
      disc cL = M.face (M.flip (p 2 0)) ∧ disc cR = M.face (M.flip (p 3 0)) ∧
      disc cU = M.face (M.flip (p 4 0)) := by
  obtain ⟨pair, b₀, arcs, segs, c, hR, hsegs, has, -, hpair, hpair', hc⟩ :=
    h.exists_pathRim p hinj hΓ
      (T := .spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil)))
      (w := [(0, true), (2, true), (0, false), (1, true), (3, true), (1, false), (4, true)])
      (la := [(0, true), (1, true)]) (lc := [2, 3, 4]) (s₀ := (0, true))
      (.spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil))) (by simp) (by decide) (by decide)
      hY (fun i a => (hY' i a).trans (by fin_cases i <;> simp)) hinner
      (fun i hi => hcircle i (by fin_cases hi <;> decide))
      (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, pathStart, pathStop,
          cond_true, cond_false, M.flip_flip]
        exact ⟨hleft.1, hleft.2, houter.2.1, hright.1, hright.2, houter.1⟩)
      rfl
      (by
        intro s hs
        obtain rfl : s = (4, true) := by simpa using hs.symm
        exact houter.2.2)
      (fun i hi => hbase i (by fin_cases hi <;> decide))
  obtain ⟨A₁, tl, rfl, h1, htl⟩ := List.map_eq_cons_iff.1 has
  obtain ⟨A₂, tl, rfl, h2, htl⟩ := List.map_eq_cons_iff.1 htl
  obtain rfl := List.map_eq_nil_iff.1 htl
  have hshape : ∀ {segs arcs cs : List (List Rm)},
      TreeShape.IsSegmentWord (fun A => (A.map pair).reverse)
          (.spike (.leaf .nil) (.spike (.leaf .nil) (.leaf .nil))) segs arcs cs →
        ∃ A A' B B' B'', segs = [A, B, (A.map pair).reverse, A', B', (A'.map pair).reverse, B''] ∧
          arcs = [A, A'] ∧ cs = [B, B', B''] := by
    intro segs arcs cs h'
    cases h' with
    | spike g₁ g₂ =>
      cases g₁ with
      | leaf g₃ =>
        cases g₃
        cases g₂ with
        | spike g₄ g₅ =>
          cases g₄ with
          | leaf g₆ =>
            cases g₆
            cases g₅ with
            | leaf g₇ =>
              cases g₇
              exact ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  obtain ⟨B₁, B₂, CL, CR, CU, rfl, e, ecs⟩ := hshape hR.segWord
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e ecs hsegs
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨eL, eR, eU⟩ := ecs
  obtain ⟨_, hCL, -, -, hCR, -, hCU⟩ := hsegs
  obtain ⟨hne₁, hneL, -, hne₂, hneR, -, hneU⟩ :
      A₁ ≠ [] ∧ CL ≠ [] ∧ True ∧ A₂ ≠ [] ∧ CR ≠ [] ∧ True ∧ CU ≠ [] := by
    have := hR.ne_nil
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
    exact ⟨this.1, this.2.1, trivial, this.2.2.2.1, this.2.2.2.2.1, trivial, this.2.2.2.2.2.2⟩
  refine ⟨pair, b₀, A₁, A₂, CL, CR, CU, c 2, c 3, c 4,
    ⟨?_, ⟨hne₂, hneL, hneR, hneU⟩, ?_, fun b => ?_, fun b hb => hR.pair_arc b (by simpa using hb),
      fun b hb => ?_, ⟨?_, ?_, ?_⟩, fun i => by simpa using hR.covered i⟩,
    ?_, hpair, hpair', hc 2 (by simp) 0, hc 3 (by simp) 0, hc 4 (by simp) 0⟩
  · obtain ⟨A, segs', es, hA⟩ := hR.head_eq
    obtain ⟨rfl, -⟩ := List.cons.inj es
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne₁
    exact congrArg some hA
  · simpa [List.append_assoc] using hR.word
  · have := hR.cover b
    simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, List.mem_append, List.mem_reverse, List.map_append] at this ⊢
    tauto
  · simp only [List.mem_append, ← eL, ← eR, ← eU, List.mem_reverse] at hb
    rcases hb with (hb | hb) | hb <;> exact hR.pair_circle _ b hb
  · rw [← eL, List.reverse_reverse]
  · rw [← eR, List.reverse_reverse]
  · rw [← eU, List.reverse_reverse]
  · simp [h1, h2, hCL, hCR, hCU, pathDarts, List.ofFn_succ (n := 4), List.ofFn_succ (n := 3),
      List.ofFn_succ (n := 2), List.ofFn_succ (n := 1), List.ofFn_succ (n := 0)]

variable {p : Fin 6 → Fin (N + 1) → D}

/-- **The rims of the two pants of a braiding.**  A band along the spine without the arc `c`,
which is `5` or `3`, has the rim of pants along the paths `4, 3, 1, 2, 0`, respectively
`5, 4, 2, 1, 0`, when the discs are beyond the circles and based at their marked points. -/
theorem IsBraidTurns.exists_isPantsRim (h : IsBraidTurns M Γ p) {c : Fin 6} {is : Fin 5 → Fin 6}
    (hcase : c = 5 ∧ is = ![4, 3, 1, 2, 0] ∨ c = 3 ∧ is = ![5, 4, 2, 1, 0])
    (hΓ' : ∀ x, M.edge x ∈ Γ' ↔ ∃ i, i ≠ c ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (hband : IsBandIn S M o base Y Γ' j disc)
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ 3 ≤ i)
    (hdisc : ∀ x y, Y (M.face x) ≠ none → Y (M.face y) ≠ none → M.vert x = M.vert y → x = y)
    (hbase : ∀ f, Y f ≠ none → ∃ i : Fin 6, i.1 < 3 ∧ M.vert (base.1 f) = M.vert (p i 0)) :
    ∃ (pair : Rm → Rm) (root : Rm) (A₁ A₂ CL CR CU : List Rm) (cL cR cU : κ),
      IsPantsRim S pair root A₁ A₂ CL CR CU cL cR cU ∧
      [A₁, A₂, CL, CR, CU].map (List.map j) =
        (List.ofFn is).map (fun i => List.ofFn (p i)) ∧
      (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) ∧
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) ∧
      disc cL = M.face (M.flip (p (is 2) 0)) ∧ disc cR = M.face (M.flip (p (is 3) 0)) ∧
      disc cU = M.face (M.flip (p (is 4) 0)) := by
  have hinj : Function.Injective is := by rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hne : ∀ i, is i ≠ c := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hsurj : ∀ i, i ≠ c → ∃ i', is i' = i := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlt : ∀ i, 3 ≤ is i ↔ i < 2 := by rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hsub : Γ' ⊆ Γ := fun e he => by
    obtain ⟨x, rfl⟩ := M.edge_surjective e
    obtain ⟨i, -, a, ha⟩ := (hΓ' x).1 he
    exact (h.edge_mem x).2 ⟨i, a, ha⟩
  have hoff : ∀ a, M.edge (p c a) ∉ Γ' ∧ M.edge (M.flip (p c a)) ∉ Γ' := by
    intro a
    have : ∀ s, M.edge (cond s (p c a) (M.flip (p c a))) ∉ Γ' := fun s he => by
      obtain ⟨i, hi, b, e | e⟩ := (hΓ' _).1 he
      · exact hi (congrArg (·.1) (h.injective (a₁ := (c, a, s)) (a₂ := (i, b, true)) e)).symm
      · exact hi (congrArg (·.1) (h.injective (a₁ := (c, a, s)) (a₂ := (i, b, false)) e)).symm
    exact ⟨this true, this false⟩
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := h.next_outer
  obtain ⟨l₁, l₂, l₃⟩ := h.next_left
  obtain ⟨r₁, r₂, r₃, r₄⟩ := h.next_right
  have hmark : ∀ i : Fin 6, i.1 < 3 →
      M.vert (M.flip (p i (Fin.last N))) = M.vert (p i 0) := fun i hi => by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert hi; fin_cases i <;> simp) with
      rfl | rfl | rfl
    exacts [o₅.vert_eq.symm, l₃.vert_eq.symm, r₄.vert_eq.symm]
  obtain ⟨pair, root, A₁, A₂, CL, CR, CU, cL, cR, cU, hR, hmap, hpair, hpair', hL, hRt, hU⟩ :=
    hband.exists_isPantsRim
    (fun i => p (is i))
    (fun x y e => by
      have e' := h.injective (a₁ := (is x.1, x.2)) (a₂ := (is y.1, y.2)) e
      exact Prod.ext (hinj (Prod.ext_iff.1 e').1) (Prod.ext_iff.1 e').2)
    (fun d => (hΓ' d).trans ⟨fun ⟨i, hi, a, ha⟩ => by
      obtain ⟨i', rfl⟩ := hsurj i hi
      exact ⟨i', a, ha⟩, fun ⟨i, a, ha⟩ => ⟨is i, hne i, a, ha⟩⟩)
    (fun i a => hY _ a) (fun i a => (hY' _ a).trans (hlt i))
    (fun i a => (h.inner (is i) a).imp (IsNextIn.mono hsub) (IsNextIn.mono hsub))
    (fun i hi => by
      have hi' : (is i).1 < 3 := Fin.lt_def.1 (not_le.1 fun h' => not_lt.2 hi ((hlt i).1 h'))
      rcases (show is i = 0 ∨ is i = 1 ∨ is i = 2 by
        revert hi'; generalize is i = x; fin_cases x <;> simp) with e | e | e <;> rw [e]
      exacts [o₅.mono hsub, l₃.mono hsub, r₄.mono hsub])
    (by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨l₁.mono hsub, l₂.mono hsub⟩, ⟨r₁.mono hsub, r₂.trans hsub (hoff _).2 r₃⟩])
    (by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨r₁.trans hsub (hoff _).2 r₂, r₃.mono hsub⟩, ⟨l₁.mono hsub, l₂.mono hsub⟩])
    (by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨o₁.mono hsub, o₂.mono hsub, o₃.trans hsub (hoff _).1 o₄⟩,
        ⟨o₁.trans hsub (hoff _).1 o₂, o₃.mono hsub, o₄.mono hsub⟩])
    fun i hi a e => by
      have hd : Y (M.face (M.flip (p (is i) a))) ≠ none := fun e' =>
        not_lt.2 hi ((hlt i).1 ((hY' _ a).1 e'))
      obtain ⟨i', hi', hv⟩ := hbase _ hd
      rw [e, ← hmark i' hi'] at hv
      have e' := hdisc _ _ hd (fun e'' => by
        have := (hY' i' _).1 e''
        exact absurd this (by rw [Fin.le_def]; simpa using hi')) hv
      exact congrArg (·.2.1)
        (h.injective (a₁ := (is i, a, false)) (a₂ := (i', Fin.last N, false)) e')
  exact ⟨pair, root, A₁, A₂, CL, CR, CU, cL, cR, cU, hR,
    hmap.trans (by rw [List.map_ofFn]; rfl), hpair, hpair', hL, hRt, hU⟩

end ShortProofs.TuraevViroExtended

end
