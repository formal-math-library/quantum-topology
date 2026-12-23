import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Morse

/-!
# A replacement for each kind of saddle

The band of a saddle joins two edges, an edge and a free circle, an edge with itself, two free
circles, or a free circle with itself; in each case extra marks at the band give a replacement.

## Main results

* `exists_isSaddle`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram}

/-- The edge at a slot, named by the slot where it leaves. -/
lemma exists_markAt_eq (x : Fin D.numCrossings × Fin 4) :
    ∃ y : {z // D.isOutgoing z = true}, markAt D x = .inl y := by
  unfold markAt
  split <;> exact ⟨_, rfl⟩

/-- A band between two edges. -/
theorem exists_isSaddle_betweenEdges (x u : Fin D.numCrossings × Fin 4)
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u)
    (inFace : D.CanBand x u) :
    ∃ L : DiagramMatching D (D.saddle (.betweenEdges x u hx hu ne inFace)),
      L.IsSaddle (.betweenEdges x u hx hu ne inFace) ∧ L.HasExchangedArcs := by
  let b : D.SaddleBand := .betweenEdges x u hx hu ne inFace
  have hin : ∀ y, D.isOutgoing y = true → D.edge y ≠ x ∧ D.edge y ≠ u := fun y hy => by
    constructor <;> intro h
    · simp [← h, D.isOutgoing_edge, hy] at hx
    · simp [← h, D.isOutgoing_edge, hy] at hu
  have hedge : ∀ y, D.isOutgoing y = true → (D.saddle b).edge y =
      if y = x then D.edge u else if y = u then D.edge x else D.edge y := fun y hy => by
    show Equiv.swap x u (Equiv.swap (D.edge x) (D.edge u) (D.edge y)) = _
    split_ifs with h h'
    · rw [h, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hin u hu).1 (hin u hu).2]
    · rw [h', Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hin x hx).1 (hin x hx).2]
    · rw [Equiv.swap_apply_of_ne_of_ne (D.edge.injective.ne h) (D.edge.injective.ne h'),
        Equiv.swap_apply_of_ne_of_ne (hin y hy).1 (hin y hy).2]
  have hout : ∀ y, (D.saddle b).isOutgoing y = D.isOutgoing y := fun _ => rfl
  have hex : (D.saddle b).edge x = D.edge u := by rw [hedge x hx, if_pos rfl]
  have heu : (D.saddle b).edge u = D.edge x := by rw [hedge u hu, if_neg ne.symm, if_pos rfl]
  refine exists_isSaddle_of_exchange b (plainNames D) (plainNames (D.saddle b)) (Equiv.refl _)
    (fun y => (plainNames_slotName y).trans (plainNames_slotName (D := D.saddle b) y).symm)
    (.inl (.inl (D.edge x))) (.inl (.inl x)) (.inl (.inl (D.edge u))) (.inl (.inl u))
    ?_ ?_ ?_ ?_ ?_ ?_ (plainNames_isArc.2 (.inl ⟨x, hx, rfl, rfl⟩))
    (plainNames_isArc.2 (.inl ⟨u, hu, rfl, rfl⟩))
    (plainNames_isArc.2 (.inl ⟨u, hu, by rw [heu]; rfl, rfl⟩))
    (plainNames_isArc.2 (.inl ⟨x, hx, by rw [hex]; rfl, rfl⟩)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 6 simp [hin x hx, hin u hu, ne]
  · intro a c h
    rcases plainNames_isArc.1 h with ⟨y, hy, rfl, rfl⟩ | ⟨f, rfl, rfl⟩
    · by_cases h₁ : y = x
      · exact .inl (by rw [h₁])
      by_cases h₂ : y = u
      · exact .inr (.inl (by rw [h₂]))
      refine .inr (.inr (plainNames_isArc.2 (.inl ⟨y, hy, ?_, rfl⟩)))
      rw [hedge y hy, if_neg h₁, if_neg h₂]
      rfl
    · exact .inr (.inr (plainNames_isArc.2 (.inr ⟨f, rfl, rfl⟩)))
  · intro a c h
    rcases (plainNames_isArc (D := D.saddle b)).1 h with ⟨y, hy, ha, hc⟩ | ⟨f, ha, hc⟩
    · obtain rfl : a = .inl (.inl ((D.saddle b).edge y)) := ha
      obtain rfl : c = .inl (.inl y) := hc
      rw [hedge y hy]
      split_ifs with h₁ h₂
      · exact .inr (.inl (by rw [h₁]))
      · exact .inl (by rw [h₂])
      · exact .inr (.inr (plainNames_isArc.2 (.inl ⟨y, hy, rfl, rfl⟩)))
    · exact .inr (.inr (plainNames_isArc.2 (.inr ⟨f, ha, hc⟩)))
  · rintro i ((y | f) | e) h
    · exact .inl (absurd h (by
        change markAt D y ≠ _
        obtain ⟨_, he⟩ := exists_markAt_eq y
        simp [he]))
    · obtain rfl : f = i := Sum.inr.inj h
      exact .inl rfl
    · exact e.elim
  · exact markAt_edge D x
  · exact markAt_edge D u
  · show markAt (D.saddle b) (D.edge u) = markAt (D.saddle b) x
    rw [← hex]
    exact markAt_edge _ _
  · show markAt (D.saddle b) (D.edge x) = markAt (D.saddle b) u
    rw [← heu]
    exact markAt_edge _ _

/-- The point of an edge. -/
lemma owner_inl_ne_inr (y : Fin D.numCrossings × Fin 4) (f : Fin D.numFreeCircles) :
    markAt D y ≠ .inr f := by
  obtain ⟨_, he⟩ := exists_markAt_eq y
  simp [he]

/-- A band between an edge and a free circle. -/
theorem exists_isSaddle_edgeCircle (x : Fin D.numCrossings × Fin 4) (i : Fin D.numFreeCircles) :
    ∃ L : DiagramMatching D (D.saddle (.edgeCircle x i)),
      L.IsSaddle (.edgeCircle x i) ∧ L.HasExchangedArcs := by
  obtain ⟨⟨x₀, hout⟩, hx₀⟩ := exists_markAt_eq x
  let b : D.SaddleBand := .edgeCircle x i
  let D' : LinkDiagram := D.saddle b
  let z₀ : Mark D' := .inl ⟨x₀, hout⟩
  have hx₀' : markAt D' x = z₀ :=
    (markAt_eq_inl_iff (D := D') x ⟨x₀, hout⟩).2 ((markAt_eq_inl_iff x ⟨x₀, hout⟩).1 hx₀)
  have hm : markAt D x₀ = .inl ⟨x₀, hout⟩ := markAt_of_isOutgoing hout
  let N := extraNames (D := D) (E := Unit) (fun z => if z = .inr i then [()] else [])
    (fun _ => .inr i) (fun z => by split <;> simp)
    (fun e z => by by_cases h : z = .inr i <;> simp [h, eq_comm])
  let N' := extraNames (D := D') (E := Fin 2) (fun z => if z = z₀ then [0, 1] else [])
    (fun _ => z₀) (fun z => by split <;> simp)
    (fun e z => by
      by_cases h : z = z₀
      · subst h
        revert e
        simp [Fin.forall_fin_two]
      · simp [h, eq_comm])
  let F : PlainName D ⊕ Unit ≃ PlainName D' ⊕ Fin 2 :=
    { toFun := Sum.elim
        (Sum.elim (fun y => .inl (.inl y)) fun j =>
          if h : j = i then .inr 1 else .inl (.inr (skipEquiv i ⟨j, h⟩)))
        fun _ => .inr 0
      invFun := Sum.elim
        (Sum.elim (fun y => .inl (.inl y)) fun k => .inl (.inr ((skipEquiv i).symm k).1))
        ![.inr (), .inl (.inr i)]
      left_inv := by
        rintro ((y | j) | ⟨⟩)
        · rfl
        · by_cases h : j = i
          · simp [h]
          · simp only [Sum.elim_inl, Sum.elim_inr, dif_neg h]
            exact congrArg (fun p => Sum.inl (Sum.inr p))
              (congrArg Subtype.val ((skipEquiv i).symm_apply_apply ⟨j, h⟩))
        · rfl
      right_inv := by
        rintro ((y | k) | k)
        · rfl
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_neg ((skipEquiv i).symm k).2]
          exact congrArg (fun p => Sum.inl (Sum.inr p)) ((skipEquiv i).apply_symm_apply k)
        · fin_cases k <;> simp }
  have hFi : F (.inl (.inr i)) = .inr 1 := by simp [F]
  have hFj : ∀ j (h : j ≠ i), F (.inl (.inr j)) = .inl (.inr (skipEquiv i ⟨j, h⟩)) :=
    fun j h => dif_neg h
  refine exists_isSaddle_of_exchange b N N' F (fun y => ?_)
    (.inl (.inl (D.edge x₀))) (.inl (.inl x₀)) (.inr ()) (.inl (.inr i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (congrArg F (extraNames_slotName _ _ _ _ y)).trans
      (extraNames_slotName (D := D') _ _ _ _ y).symm
  iterate 6 simp [D.edge_ne]
  · exact isArc_edge _ _ _ _ (y := ⟨x₀, hout⟩) (if_neg Sum.inl_ne_inr)
  · exact isArc_of_circle _ _ _ _ (f := i) (if_pos rfl) List.mem_cons_self
  · rw [hFi]
    exact isArc_of_edge (D := D') _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact isArc_of_edge (D := D') _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl) List.mem_cons_self
  · intro a c h
    rcases isArc_cases _ _ _ _ h with ⟨y, hy, -, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩ | ⟨z, hz, hac⟩
    · by_cases h₁ : y = x₀
      · exact .inl (by rw [h₁])
      · exact .inr (.inr (isArc_edge (D := D') _ _ _ _ (y := ⟨y, hy⟩)
          (if_neg fun e => h₁ (congrArg Subtype.val (Sum.inl.inj e)))))
    · have hne : f ≠ i := fun e => by simp [e] at hf
      rw [hFj f hne]
      exact .inr (.inr (isArc_circle (D := D') _ _ _ _ (if_neg Sum.inr_ne_inl)))
    · obtain rfl : z = .inr i := by simpa using hz
      simp only [↓reduceIte, Sum.elim_inr] at hac
      simp at hac
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl rfl)
      · rw [hFi]
        exact .inr (.inr (isArc_of_edge (D := D') _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro a c h
    rcases isArc_cases (D := D') _ _ _ _ h with ⟨y, hy, hne, ha, hc⟩ | ⟨f, -, ha, hc⟩ | ⟨z, hz, hac⟩
    · obtain rfl : a = .inl (.inl (D.edge y)) := (Equiv.eq_symm_apply F).2 ha
      obtain rfl : c = .inl (.inl y) := (Equiv.eq_symm_apply F).2 hc
      exact .inr (.inr (isArc_edge (D := D) _ _ _ _ (y := ⟨y, hy⟩) (if_neg Sum.inl_ne_inr)))
    · obtain rfl : a = .inl (.inr ((skipEquiv i).symm f).1) := (Equiv.eq_symm_apply F).2 ha
      obtain rfl : c = .inl (.inr ((skipEquiv i).symm f).1) := (Equiv.eq_symm_apply F).2 hc
      exact .inr (.inr (isArc_circle (D := D) _ _ _ _
        (if_neg fun he => ((skipEquiv i).symm f).2 (Sum.inr.inj he))))
    · obtain rfl : z = z₀ := by simpa using hz
      simp only [↓reduceIte, z₀, Sum.elim_inl] at hac
      have hac' : (F a, F c) ∈ [(.inr 0, .inl (.inl x₀)), (.inr 1, .inr 0),
          ((.inl (.inl (D.edge x₀)) : PlainName D' ⊕ Fin 2), (.inr 1 : PlainName D' ⊕ Fin 2))] :=
        hac
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
      rcases hac' with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
        obtain rfl := (Equiv.eq_symm_apply F).2 ha <;>
        obtain rfl := (Equiv.eq_symm_apply F).2 hc
      · exact .inr (.inl rfl)
      · exact .inr (.inr (isArc_of_circle (D := D) _ _ _ _ (f := i) (if_pos rfl)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact .inl rfl
  · intro j a h
    have hp : b.point (.inr i) = .inl x := dif_pos rfl
    refine .inl ?_
    rcases a with (y | f) | ⟨⟩
    · exact absurd h (owner_inl_ne_inr y j)
    · obtain rfl : f = j := Sum.inr.inj h
      by_cases h₁ : f = i
      · subst h₁
        rw [hp, hFi]
        exact hx₀'.symm
      · rw [hFj f h₁]
        exact (congrArg (pointMark D') (dif_neg h₁ : b.point (.inr f) = _)).symm
    · obtain rfl : i = j := Sum.inr.inj h
      rw [hp]
      exact hx₀'.symm
  · exact ((markAt_edge D x₀).trans hm).trans hx₀.symm
  · rfl
  · exact hx₀'.symm
  · exact ((markAt_edge D' x₀).trans (markAt_of_isOutgoing (D := D') hout)).trans hx₀'.symm

/-- A band from an edge to itself. -/
theorem exists_isSaddle_onEdge (x : Fin D.numCrossings × Fin 4) :
    ∃ L : DiagramMatching D (D.saddle (.onEdge x)),
      L.IsSaddle (.onEdge x) ∧ L.HasExchangedArcs := by
  obtain ⟨⟨x₀, hout⟩, hx₀⟩ := exists_markAt_eq x
  let b : D.SaddleBand := .onEdge x
  let D' : LinkDiagram := D.saddle b
  let last : Fin D'.numFreeCircles := Fin.last D.numFreeCircles
  have hx₀' : markAt D' x = .inl ⟨x₀, hout⟩ :=
    (markAt_eq_inl_iff (D := D') x ⟨x₀, hout⟩).2 ((markAt_eq_inl_iff x ⟨x₀, hout⟩).1 hx₀)
  have hm : markAt D x₀ = .inl ⟨x₀, hout⟩ := markAt_of_isOutgoing hout
  let z₀ : Mark D := .inl ⟨x₀, hout⟩
  let N := extraNames (D := D) (E := Fin 2) (fun z => if z = z₀ then [0, 1] else [])
    (fun _ => z₀) (fun z => by split <;> simp)
    (fun e z => by
      by_cases h : z = z₀
      · subst h
        revert e
        simp [Fin.forall_fin_two]
      · simp [h, eq_comm])
  let N' := extraNames (D := D') (E := Unit)
    (fun z => if z = .inr last then [()] else []) (fun _ => .inr last)
    (fun z => by split <;> simp)
    (fun e z => by by_cases h : z = .inr last <;> simp [h, eq_comm])
  let g : PlainName D ⊕ Fin 2 → PlainName D' ⊕ Unit :=
    Sum.elim (Sum.elim (fun y => .inl (.inl y)) fun j => .inl (.inr (Fin.castSucc j)))
      ![.inl (.inr last), .inr ()]
  let F : PlainName D ⊕ Fin 2 ≃ PlainName D' ⊕ Unit := Equiv.ofBijective g ⟨by
    rintro ((y | l) | e) ((y' | l') | e') h
    case inl.inl.inl.inl => exact congrArg _ (congrArg _ (Sum.inl.inj (Sum.inl.inj h)))
    case inl.inr.inl.inr =>
      exact congrArg _ (congrArg _ (Fin.castSucc_injective _ (Sum.inr.inj (Sum.inl.inj h))))
    case inr.inr => fin_cases e <;> fin_cases e' <;> simp [g] at h ⊢
    all_goals try fin_cases e
    all_goals try fin_cases e'
    all_goals first
      | (simp [g] at h; done)
      | exact absurd (Sum.inr.inj (Sum.inl.inj h)) (Fin.castSucc_ne_last _)
      | exact absurd (Sum.inr.inj (Sum.inl.inj h)).symm (Fin.castSucc_ne_last _),
    by
      rintro ((y | k) | ⟨⟩)
      · exact ⟨.inl (.inl y), rfl⟩
      · induction k using Fin.lastCases with
        | last => exact ⟨.inr 0, rfl⟩
        | cast j => exact ⟨.inl (.inr j), rfl⟩
      · exact ⟨.inr 1, rfl⟩⟩
  refine exists_isSaddle_of_exchange b N N' F (fun y => ?_)
    (.inr 0) (.inl (.inl x₀)) (.inl (.inl (D.edge x₀))) (.inr 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (congrArg F (extraNames_slotName _ _ _ _ y)).trans
      (extraNames_slotName (D := D') _ _ _ _ y).symm
  iterate 6 simp [D.edge_ne]
  · exact isArc_of_edge _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl) List.mem_cons_self
  · exact isArc_of_edge _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact isArc_of_circle (D := D') _ _ _ _ (f := last) (if_pos rfl)
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact isArc_edge (D := D') _ _ _ _ (y := ⟨x₀, hout⟩) (if_neg Sum.inl_ne_inr)
  · intro a c h
    rcases isArc_cases _ _ _ _ h with ⟨y, hy, hne, rfl, rfl⟩ | ⟨f, -, rfl, rfl⟩ | ⟨z, hz, hac⟩
    · exact .inr (.inr (isArc_edge (D := D') _ _ _ _ (y := ⟨y, hy⟩) (if_neg Sum.inl_ne_inr)))
    · exact .inr (.inr (isArc_circle (D := D') _ _ _ _
        (if_neg fun e => Fin.castSucc_ne_last f (Sum.inr.inj e))))
    · obtain rfl : z = z₀ := by simpa using hz
      simp only [↓reduceIte, z₀, Sum.elim_inl] at hac
      have hac' : (a, c) ∈ [(.inr 0, .inl (.inl x₀)), (.inr 1, .inr 0),
          ((.inl (.inl (D.edge x₀)) : PlainName D ⊕ Fin 2), (.inr 1 : PlainName D ⊕ Fin 2))] :=
        hac
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr (isArc_of_circle (D := D') _ _ _ _ (f := last) (if_pos rfl)
          List.mem_cons_self))
      · exact .inr (.inl rfl)
  · intro a c h
    rcases isArc_cases (D := D') _ _ _ _ h with ⟨y, hy, -, ha, hc⟩ | ⟨f, hf, ha, hc⟩ | ⟨z, hz, hac⟩
    · obtain rfl : a = .inl (.inl (D.edge y)) := F.injective ha
      obtain rfl : c = .inl (.inl y) := F.injective hc
      by_cases h₁ : y = x₀
      · exact .inr (.inl (by rw [h₁]))
      · exact .inr (.inr (isArc_edge (D := D) _ _ _ _ (y := ⟨y, hy⟩)
          (if_neg fun e => h₁ (congrArg Subtype.val (Sum.inl.inj e)))))
    · induction f using Fin.lastCases with
      | last => simp [last] at hf
      | cast j =>
        obtain rfl : a = .inl (.inr j) := F.injective ha
        obtain rfl : c = .inl (.inr j) := F.injective hc
        exact .inr (.inr (isArc_circle (D := D) _ _ _ _ (if_neg Sum.inr_ne_inl)))
    · obtain rfl : z = .inr last := by simpa using hz
      simp only [↓reduceIte, Sum.elim_inr] at hac
      have hac' : (F a, F c) ∈ [(.inr (), .inl (.inr last)),
          ((.inl (.inr last) : PlainName D' ⊕ Unit), (.inr () : PlainName D' ⊕ Unit))] := hac
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
      rcases hac' with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · obtain rfl : a = .inr 1 := F.injective ha
        obtain rfl : c = .inr 0 := F.injective hc
        exact .inr (.inr (isArc_of_edge (D := D) _ _ _ _ (y := ⟨x₀, hout⟩) (if_pos rfl)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · obtain rfl : a = .inr 0 := F.injective ha
        obtain rfl : c = .inr 1 := F.injective hc
        exact .inl rfl
  · intro j a h
    refine .inl ?_
    rcases a with (y | f) | e
    · exact absurd h (owner_inl_ne_inr y j)
    · obtain rfl : f = j := Sum.inr.inj h
      rfl
    · exact absurd h Sum.inl_ne_inr
  · exact hx₀.symm
  · exact ((markAt_edge D x₀).trans hm).trans hx₀.symm
  · exact ((markAt_edge D' x₀).trans (markAt_of_isOutgoing (D := D') hout)).trans hx₀'.symm
  · rfl

/-- A band between two free circles. -/
theorem exists_isSaddle_betweenCircles (i j : Fin D.numFreeCircles) (ne : i ≠ j) :
    ∃ L : DiagramMatching D (D.saddle (.betweenCircles i j ne)),
      L.IsSaddle (.betweenCircles i j ne) ∧ L.HasExchangedArcs := by
  let b : D.SaddleBand := .betweenCircles i j ne
  let D' : LinkDiagram := D.saddle b
  let k : Fin D'.numFreeCircles := skipEquiv j ⟨i, ne⟩
  let N := extraNames (D := D) (E := Fin 2)
    (fun z => if z = .inr i then [0] else if z = .inr j then [1] else [])
    ![.inr i, .inr j] (fun z => by split_ifs <;> simp)
    (fun e z => by
      by_cases h : z = .inr i <;> by_cases h' : z = .inr j <;> fin_cases e <;>
        simp_all [eq_comm])
  let N' := extraNames (D := D') (E := Fin 3)
    (fun z => if z = .inr k then [0, 1, 2] else []) (fun _ => .inr k)
    (fun z => by split <;> simp)
    (fun e z => by
      by_cases h : z = .inr k
      · subst h
        fin_cases e <;> simp
      · simp [h, eq_comm])
  let F : PlainName D ⊕ Fin 2 ≃ PlainName D' ⊕ Fin 3 :=
    { toFun := Sum.elim
        (Sum.elim (fun y => .inl (.inl y)) fun l =>
          if h : l = j then .inr 1 else .inl (.inr (skipEquiv j ⟨l, h⟩)))
        ![.inr 2, .inr 0]
      invFun := Sum.elim
        (Sum.elim (fun y => .inl (.inl y)) fun l => .inl (.inr ((skipEquiv j).symm l).1))
        ![.inr 1, .inl (.inr j), .inr 0]
      left_inv := by
        rintro ((y | l) | e)
        · rfl
        · by_cases h : l = j
          · simp [h]
          · simp only [Sum.elim_inl, Sum.elim_inr, dif_neg h]
            exact congrArg (fun p => Sum.inl (Sum.inr p))
              (congrArg Subtype.val ((skipEquiv j).symm_apply_apply ⟨l, h⟩))
        · fin_cases e <;> simp
      right_inv := by
        rintro ((y | l) | e)
        · rfl
        · simp only [Sum.elim_inl, Sum.elim_inr, dif_neg ((skipEquiv j).symm l).2]
          exact congrArg (fun p => Sum.inl (Sum.inr p)) ((skipEquiv j).apply_symm_apply l)
        · fin_cases e <;> simp }
  have hFj : F (.inl (.inr j)) = .inr 1 := by simp [F]
  have hFl : ∀ l (h : l ≠ j), F (.inl (.inr l)) = .inl (.inr (skipEquiv j ⟨l, h⟩)) :=
    fun l h => dif_neg h
  refine exists_isSaddle_of_exchange b N N' F (fun y => ?_)
    (.inr 0) (.inl (.inr i)) (.inr 1) (.inl (.inr j))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (congrArg F (extraNames_slotName _ _ _ _ y)).trans
      (extraNames_slotName (D := D') _ _ _ _ y).symm
  iterate 6 simp [ne]
  · exact isArc_of_circle _ _ _ _ (f := i) (if_pos rfl) List.mem_cons_self
  · exact isArc_of_circle _ _ _ _ (f := j)
      ((if_neg fun e => ne (Sum.inr.inj e).symm).trans (if_pos rfl)) List.mem_cons_self
  · rw [hFj]
    exact isArc_of_circle (D := D') _ _ _ _ (f := k) (if_pos rfl)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [hFl i ne]
    exact isArc_of_circle (D := D') _ _ _ _ (f := k) (if_pos rfl) List.mem_cons_self
  · intro a c h
    rcases isArc_cases _ _ _ _ h with ⟨y, hy, -, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩ | ⟨z, hz, hac⟩
    · exact .inr (.inr (isArc_edge (D := D') _ _ _ _ (y := ⟨y, hy⟩) (if_neg Sum.inl_ne_inr)))
    · have hi : f ≠ i := fun e => by simp [e] at hf
      have hj : f ≠ j := fun e => by simp [e, ne.symm] at hf
      rw [hFl f hj]
      refine .inr (.inr (isArc_circle (D := D') _ _ _ _ (if_neg fun e => hi ?_)))
      exact congrArg Subtype.val ((skipEquiv j).injective (Sum.inr.inj e))
    · by_cases hzi : z = .inr i
      · subst hzi
        simp only [↓reduceIte, Sum.elim_inr] at hac
        have hac' : (a, c) ∈ [(.inr 0, .inl (.inr i)),
            ((.inl (.inr i) : PlainName D ⊕ Fin 2), (.inr 0 : PlainName D ⊕ Fin 2))] := hac
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
        rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl rfl
        · rw [hFl i ne]
          exact .inr (.inr (isArc_of_circle (D := D') _ _ _ _ (f := k) (if_pos rfl)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · obtain rfl : z = .inr j := by simpa [hzi] using hz
        simp only [hzi, ↓reduceIte, Sum.elim_inr] at hac
        have hac' : (a, c) ∈ [(.inr 1, .inl (.inr j)),
            ((.inl (.inr j) : PlainName D ⊕ Fin 2), (.inr 1 : PlainName D ⊕ Fin 2))] := hac
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
        rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (.inl rfl)
        · rw [hFj]
          exact .inr (.inr (isArc_of_circle (D := D') _ _ _ _ (f := k) (if_pos rfl)
            (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro a c h
    rcases isArc_cases (D := D') _ _ _ _ h with ⟨y, hy, -, ha, hc⟩ | ⟨f, hf, ha, hc⟩ | ⟨z, hz, hac⟩
    · obtain rfl : a = .inl (.inl (D.edge y)) := F.injective ha
      obtain rfl : c = .inl (.inl y) := F.injective hc
      exact .inr (.inr (isArc_edge (D := D) _ _ _ _ (y := ⟨y, hy⟩)
        ((if_neg Sum.inl_ne_inr).trans (if_neg Sum.inl_ne_inr))))
    · obtain rfl : a = .inl (.inr ((skipEquiv j).symm f).1) := (Equiv.eq_symm_apply F).2 ha
      obtain rfl : c = .inl (.inr ((skipEquiv j).symm f).1) := (Equiv.eq_symm_apply F).2 hc
      refine .inr (.inr (isArc_circle (D := D) _ _ _ _
        ((if_neg fun e => ?_).trans (if_neg fun e => ((skipEquiv j).symm f).2 (Sum.inr.inj e)))))
      have : f = k := ((skipEquiv j).apply_symm_apply f).symm.trans
        (congrArg (skipEquiv j) (Subtype.ext (Sum.inr.inj e) :
          (skipEquiv j).symm f = ⟨i, ne⟩))
      simp [this] at hf
    · obtain rfl : z = .inr k := by simpa using hz
      simp only [↓reduceIte, Sum.elim_inr] at hac
      have hac' : (F a, F c) ∈ [(.inr 0, .inl (.inr k)), (.inr 1, .inr 0), (.inr 2, .inr 1),
          ((.inl (.inr k) : PlainName D' ⊕ Fin 3), (.inr 2 : PlainName D' ⊕ Fin 3))] := hac
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
      have hk : F.symm (.inl (.inr k)) = .inl (.inr i) :=
        congrArg (fun l => Sum.inl (Sum.inr l))
          (congrArg Subtype.val ((skipEquiv j).symm_apply_apply ⟨i, ne⟩))
      rcases hac' with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
        obtain rfl := (Equiv.eq_symm_apply F).2 ha <;>
        obtain rfl := (Equiv.eq_symm_apply F).2 hc
      · rw [hk]
        exact .inr (.inl rfl)
      · exact .inr (.inr (isArc_of_circle (D := D) _ _ _ _ (f := j)
          ((if_neg fun e => ne (Sum.inr.inj e).symm).trans (if_pos rfl))
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact .inl rfl
      · rw [hk]
        exact .inr (.inr (isArc_of_circle (D := D) _ _ _ _ (f := i) (if_pos rfl)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro l a h
    refine .inl ?_
    have hp : ∀ l' (h : l' ≠ j), b.point (.inr l') = .inr (skipEquiv j ⟨l', h⟩) :=
      fun l' h => congrArg Sum.inr (dif_neg h)
    have hpj : b.point (.inr j) = .inr k := congrArg Sum.inr (dif_pos rfl)
    rcases a with (y | f) | e
    · exact absurd h (owner_inl_ne_inr y l)
    · obtain rfl : f = l := Sum.inr.inj h
      by_cases h₁ : f = j
      · subst h₁
        rw [hpj, hFj]
        rfl
      · rw [hp f h₁, hFl f h₁]
        rfl
    · fin_cases e
      · obtain rfl : i = l := Sum.inr.inj h
        rw [hp i ne]
        rfl
      · obtain rfl : j = l := Sum.inr.inj h
        rw [hpj]
        rfl
  iterate 4 rfl

/-- A band from a free circle to itself. -/
theorem exists_isSaddle_onCircle (i : Fin D.numFreeCircles) :
    ∃ L : DiagramMatching D (D.saddle (.onCircle i)),
      L.IsSaddle (.onCircle i) ∧ L.HasExchangedArcs := by
  let b : D.SaddleBand := .onCircle i
  let D' : LinkDiagram := D.saddle b
  let last : Fin D'.numFreeCircles := Fin.last D.numFreeCircles
  let i' : Fin D'.numFreeCircles := Fin.castSucc i
  have hne : i' ≠ last := Fin.castSucc_ne_last i
  let N := extraNames (D := D) (E := Fin 3)
    (fun z => if z = .inr i then [0, 1, 2] else []) (fun _ => .inr i)
    (fun z => by split <;> simp)
    (fun e z => by
      by_cases h : z = .inr i
      · subst h
        fin_cases e <;> simp
      · simp [h, eq_comm])
  let N' := extraNames (D := D') (E := Fin 2)
    (fun z => if z = .inr i' then [0] else if z = .inr last then [1] else [])
    ![.inr i', .inr last] (fun z => by split_ifs <;> simp)
    (fun e z => by
      by_cases h : z = .inr i' <;> by_cases h' : z = .inr last <;> fin_cases e <;>
        simp_all [eq_comm])
  let g : PlainName D ⊕ Fin 3 → PlainName D' ⊕ Fin 2 :=
    Sum.elim (Sum.elim (fun y => .inl (.inl y)) fun l => .inl (.inr (Fin.castSucc l)))
      ![.inl (.inr last), .inr 1, .inr 0]
  let F : PlainName D ⊕ Fin 3 ≃ PlainName D' ⊕ Fin 2 := Equiv.ofBijective g ⟨by
    rintro ((y | l) | e) ((y' | l') | e') h
    case inl.inl.inl.inl => exact congrArg _ (congrArg _ (Sum.inl.inj (Sum.inl.inj h)))
    case inl.inr.inl.inr =>
      exact congrArg _ (congrArg _ (Fin.castSucc_injective _ (Sum.inr.inj (Sum.inl.inj h))))
    case inr.inr => fin_cases e <;> fin_cases e' <;> simp [g] at h ⊢
    all_goals try fin_cases e
    all_goals try fin_cases e'
    all_goals first
      | (simp [g] at h; done)
      | exact absurd (Sum.inr.inj (Sum.inl.inj h)) (Fin.castSucc_ne_last _)
      | exact absurd (Sum.inr.inj (Sum.inl.inj h)).symm (Fin.castSucc_ne_last _),
    by
      rintro ((y | k) | e)
      · exact ⟨.inl (.inl y), rfl⟩
      · induction k using Fin.lastCases with
        | last => exact ⟨.inr 0, rfl⟩
        | cast j => exact ⟨.inl (.inr j), rfl⟩
      · fin_cases e
        exacts [⟨.inr 2, rfl⟩, ⟨.inr 1, rfl⟩]⟩
  refine exists_isSaddle_of_exchange b N N' F (fun y => ?_)
    (.inr 0) (.inl (.inr i)) (.inr 2) (.inr 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (congrArg F (extraNames_slotName _ _ _ _ y)).trans
      (extraNames_slotName (D := D') _ _ _ _ y).symm
  iterate 6 simp
  · exact isArc_of_circle _ _ _ _ (f := i) (if_pos rfl) List.mem_cons_self
  · exact isArc_of_circle _ _ _ _ (f := i) (if_pos rfl)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact isArc_of_circle (D := D') _ _ _ _ (f := last)
      ((if_neg fun e => hne (Sum.inr.inj e).symm).trans (if_pos rfl))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact isArc_of_circle (D := D') _ _ _ _ (f := i') (if_pos rfl) List.mem_cons_self
  · intro a c h
    rcases isArc_cases _ _ _ _ h with ⟨y, hy, -, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩ | ⟨z, hz, hac⟩
    · exact .inr (.inr (isArc_edge (D := D') _ _ _ _ (y := ⟨y, hy⟩)
        ((if_neg Sum.inl_ne_inr).trans (if_neg Sum.inl_ne_inr))))
    · have hi : f ≠ i := fun e => by simp [e] at hf
      exact .inr (.inr (isArc_circle (D := D') _ _ _ _
        ((if_neg fun e => hi (Fin.castSucc_injective _ (Sum.inr.inj e))).trans
          (if_neg fun e => Fin.castSucc_ne_last f (Sum.inr.inj e)))))
    · obtain rfl : z = .inr i := by simpa using hz
      simp only [↓reduceIte, Sum.elim_inr] at hac
      have hac' : (a, c) ∈ [(.inr 0, .inl (.inr i)), (.inr 1, .inr 0), (.inr 2, .inr 1),
          ((.inl (.inr i) : PlainName D ⊕ Fin 3), (.inr 2 : PlainName D ⊕ Fin 3))] := hac
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
      rcases hac' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr (isArc_of_circle (D := D') _ _ _ _ (f := last)
          ((if_neg fun e => hne (Sum.inr.inj e).symm).trans (if_pos rfl))
          List.mem_cons_self))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (isArc_of_circle (D := D') _ _ _ _ (f := i') (if_pos rfl)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro a c h
    rcases isArc_cases (D := D') _ _ _ _ h with ⟨y, hy, -, ha, hc⟩ | ⟨f, hf, ha, hc⟩ | ⟨z, hz, hac⟩
    · obtain rfl : a = .inl (.inl (D.edge y)) := F.injective ha
      obtain rfl : c = .inl (.inl y) := F.injective hc
      exact .inr (.inr (isArc_edge (D := D) _ _ _ _ (y := ⟨y, hy⟩) (if_neg Sum.inl_ne_inr)))
    · induction f using Fin.lastCases with
      | last =>
        split at hf
        · exact absurd hf (List.cons_ne_nil _ _)
        · exact absurd ((if_pos rfl).symm.trans hf) (List.cons_ne_nil _ _)
      | cast l =>
        have hl : l ≠ i := fun e => by simp [e, i'] at hf
        obtain rfl : a = .inl (.inr l) := F.injective ha
        obtain rfl : c = .inl (.inr l) := F.injective hc
        exact .inr (.inr (isArc_circle (D := D) _ _ _ _
          (if_neg fun e => hl (Sum.inr.inj e))))
    · by_cases hzi : z = .inr i'
      · subst hzi
        simp only [↓reduceIte, Sum.elim_inr] at hac
        have hac' : (F a, F c) ∈ [(.inr 0, .inl (.inr i')),
            ((.inl (.inr i') : PlainName D' ⊕ Fin 2), (.inr 0 : PlainName D' ⊕ Fin 2))] := hac
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
        rcases hac' with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · obtain rfl : a = .inr 2 := F.injective ha
          obtain rfl : c = .inl (.inr i) := F.injective hc
          exact .inr (.inl rfl)
        · obtain rfl : a = .inl (.inr i) := F.injective ha
          obtain rfl : c = .inr 2 := F.injective hc
          exact .inr (.inr (isArc_of_circle (D := D) _ _ _ _ (f := i) (if_pos rfl)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · obtain rfl : z = .inr last := by simpa [hzi] using hz
        simp only [hzi, ↓reduceIte, Sum.elim_inr] at hac
        have hac' : (F a, F c) ∈ [(.inr 1, .inl (.inr last)),
            ((.inl (.inr last) : PlainName D' ⊕ Fin 2), (.inr 1 : PlainName D' ⊕ Fin 2))] := hac
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hac'
        rcases hac' with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · obtain rfl : a = .inr 1 := F.injective ha
          obtain rfl : c = .inr 0 := F.injective hc
          exact .inr (.inr (isArc_of_circle (D := D) _ _ _ _ (f := i) (if_pos rfl)
            (List.mem_cons_of_mem _ List.mem_cons_self)))
        · obtain rfl : a = .inr 0 := F.injective ha
          obtain rfl : c = .inr 1 := F.injective hc
          exact .inl rfl
  · intro l a h
    rcases a with (y | f) | e
    · exact absurd h (owner_inl_ne_inr y l)
    · obtain rfl : f = l := Sum.inr.inj h
      exact .inl rfl
    · obtain rfl : i = l := Sum.inr.inj h
      fin_cases e
      · exact .inr ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl rfl
  iterate 4 rfl

/-- Every saddle has a replacement, whose arcs inside exchange their heads. -/
theorem exists_isSaddle : ∀ b : D.SaddleBand,
    ∃ L : DiagramMatching D (D.saddle b), L.IsSaddle b ∧ L.HasExchangedArcs
  | .betweenEdges x u hx hu ne inFace => exists_isSaddle_betweenEdges x u hx hu ne inFace
  | .edgeCircle x i => exists_isSaddle_edgeCircle x i
  | .onEdge x => exists_isSaddle_onEdge x
  | .betweenCircles i j ne => exists_isSaddle_betweenCircles i j ne
  | .onCircle i => exists_isSaddle_onCircle i

end Canon.LinkHomology.KhovanovRozansky
