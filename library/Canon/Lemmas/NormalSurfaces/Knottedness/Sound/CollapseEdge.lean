/-
The edges seen from outside parts with the shape of plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseSetting

/-!
# The edges seen from outside

The boundary darts of a complex at edges that reach outside its parts go one to one to those of
the complex with plates in place of the parts, a part's dart to the end or side of its plate beside
the chain, and this commutes with going across the edges.

## Main definitions

* `PatternedComplex.CollapseSetting.IsExit`, `PatternedComplex.CollapseSetting.IsVisible`.
* `PatternedComplex.CollapseSetting.outside`: the dart to which a visible dart goes.

## Main results

* `PatternedComplex.CollapseSetting.boundaryMate_outside`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv StateCircles PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) (k : Fin S.count)

/-- A lake of a part off the chain at an edge that reaches the chain. -/
def IsExit (x : Fin (S.part k).size) : Prop :=
  (S.part k).IsOffChain (S.out k) x ∧
    (S.part k).boundaryMate x ∈ (S.part k).quadDarts (S.out k)

/-- A dart of the boundary at an edge that reaches outside the parts. -/
def IsVisible (d : Fin C.size) : Prop :=
  C.kind d ≠ .glued ∧ (d ∈ D.kept ∨ ∃ k x, S.IsExit k x ∧ S.emb k x = d)

/-- The dart beside the chain to which a dart goes across. -/
noncomputable def exitImage (x : Fin (S.part k).size) : Fin (C.plated D).size :=
  (C.plated D).flip (S.across (S.emb k ((S.part k).boundaryMate x)))

/-- **The dart outside the parts to which a dart goes.** -/
noncomputable def outside : Fin C.size → Fin (C.plated D).size :=
  S.byPart S.old S.exitImage

/-- A kept dart goes to itself. -/
theorem outside_of_mem {d : Fin C.size} (h : d ∈ D.kept) : S.outside d = S.old d :=
  S.byPart_of_mem _ _ h

/-- A dart of a part goes across. -/
theorem outside_emb (x : Fin (S.part k).size) : S.outside (S.emb k x) = S.exitImage k x :=
  S.byPart_emb _ _ k x

variable {k}

/-- A lake of a part off the chain is a lake of the complex. -/
theorem kind_emb_of_isOffChain {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) : C.kind (S.emb k x) = .lake :=
  (S.kind_emb k x hx.2).symm.trans hx.1

/-- A boundary dart of a part off its chain is one of the complex. -/
theorem kind_emb_ne {x : Fin (S.part k).size} (hx : x ∉ (S.part k).quadDarts (S.out k))
    (hk : (S.part k).kind x ≠ .glued) : C.kind (S.emb k x) ≠ .glued := by
  rwa [← S.kind_emb k x hx]

/-- An edge of a part lies in an edge of the complex. -/
theorem circleSetoid_emb {x y : Fin (S.part k).size}
    (h : circleSetoid (S.part k).flip (S.part k).glue x y) :
    circleSetoid C.flip C.glue (S.emb k x) (S.emb k y) := by
  refine circleSetoid_le (r := Setoid.comap (S.emb k) (circleSetoid C.flip C.glue))
    (fun z => ?_) (fun z => ?_) h
  · change circleSetoid C.flip C.glue (S.emb k z) (S.emb k ((S.part k).flip z))
    rw [S.emb_flip]
    exact circleSetoid_left _ _ _
  · change circleSetoid C.flip C.glue (S.emb k z) (S.emb k ((S.part k).glue z))
    by_cases hz : z ∈ (S.part k).quadDarts (S.out k)
    · rw [glue_eq_self (C := S.part k) (by rw [(S.chain_dart k hz).2.2.2]; exact nofun)]
    · rw [S.emb_glue k z hz]
      exact circleSetoid_right _ _ _

/-- **Inside a part the mates are those of the complex.** -/
theorem boundaryMate_emb {x : Fin (S.part k).size} (hx : x ∉ (S.part k).quadDarts (S.out k))
    (hk : (S.part k).kind x ≠ .glued)
    (hm : (S.part k).boundaryMate x ∉ (S.part k).quadDarts (S.out k)) :
    C.boundaryMate (S.emb k x) = S.emb k ((S.part k).boundaryMate x) :=
  ((eq_or_eq_boundaryMate (S.kind_emb_ne hx hk) (S.kind_emb_ne hm (kind_boundaryMate_ne hk))
    (S.circleSetoid_emb (circleSetoid_boundaryMate x))).resolve_left fun e =>
      boundaryMate_ne hk (S.emb_injective k e)).symm

variable (k)

/-- **The exits by their places**: at the two ends of a region of the chain, or at a seam. -/
theorem exit_cases {x : Fin (S.part k).size} (hx : S.IsExit k x) :
    (∃ m, ∃ hm : m < (S.out k).length,
      ((S.part k).boundaryMate x = (S.out k)[m] ∧
          S.exitImage k x = D.dartNumber (.cover (S.index k m) false)) ∨
        ((S.part k).boundaryMate x = (S.part k).next ((S.part k).next (S.out k)[m]) ∧
          S.exitImage k x = D.dartNumber (.cover (S.index k m) true))) ∨
      (S.lakes k ≠ 0 ∧
        (((S.part k).boundaryMate x = (S.part k).next ((S.out k)[0]'(S.length_pos k)) ∧
            S.exitImage k x = D.dartNumber (.side (S.index k (S.len k - 1), 1))) ∨
          ((S.part k).boundaryMate x = (S.part k).next ((S.part k).next ((S.part k).next
              ((S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt (S.length_pos k))))) ∧
            S.exitImage k x = D.dartNumber (.side (S.index k (S.out k).length, 3))))) := by
  have h := S.shape k
  obtain ⟨hoff, hw⟩ := hx
  have hn := S.length_pos k
  have hlen : (S.out k).length ≤ S.len k := Nat.le_add_right _ _
  obtain ⟨m, hm, hcase⟩ := S.quad_cases k hw
  have hnot : ∀ y, (S.part k).boundaryMate x = (S.part k).boundaryMate y →
      y ∈ (S.part k).quadDarts (S.out k) → False :=
    fun y e hy => hoff.2 ((S.part k).boundaryMate.injective e ▸ hy)
  have hpair : ∀ j (hj : j + 1 < (S.out k).length),
      (S.part k).boundaryMate ((S.part k).next ((S.part k).next
          ((S.part k).next ((S.out k)[j]'(by omega))))) =
        (S.part k).next (S.out k)[j + 1] := fun j hj =>
    (h.chain.follows ((S.out k)[j]'(by omega), (S.out k)[j + 1]) (List.mem_iff_getElem.2
      ⟨j, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩)).2
  have hclose : S.lakes k = 0 →
      (S.part k).boundaryMate ((S.part k).next ((S.part k).next ((S.part k).next
          ((S.out k)[(S.out k).length - 1]'(by omega))))) =
        (S.part k).next ((S.out k)[0]'hn) := fun hl => by
    have := h.chain.ends ((S.out k)[0]'hn)
      (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]; rfl)
      ((S.out k)[(S.out k).length - 1]'(by omega))
      (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]; rfl)
    simp only [hl, decide_true, if_true] at this
    exact this.2
  have hq₁ : ∀ j (hj : j < (S.out k).length),
      (S.part k).next ((S.part k).next ((S.part k).next (S.out k)[j])) ∈
        (S.part k).quadDarts (S.out k) := fun j hj =>
    mem_quadDarts.2 ⟨_, List.getElem_mem hj, .inr (.inr (.inr rfl))⟩
  have hq₃ : ∀ j (hj : j < (S.out k).length),
      (S.part k).next (S.out k)[j] ∈ (S.part k).quadDarts (S.out k) :=
    fun j hj => mem_quadDarts.2 ⟨_, List.getElem_mem hj, .inr (.inl rfl)⟩
  rcases hcase with ⟨e, ha⟩ | ⟨e, ha⟩ | ⟨e, ha⟩ | ⟨e, ha⟩
  · exact .inl ⟨m, hm, .inl ⟨e, by rw [exitImage, ha, plated_flip_apply]; rfl⟩⟩
  · obtain rfl : m = 0 := by
      by_contra hne
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine hnot _ ?_ (hq₁ j (by omega))
      rw [e, hpair j hm]
    have hl : S.lakes k ≠ 0 := fun hl => hnot _ (by rw [e, hclose hl]) (hq₁ _ (by omega))
    refine .inr ⟨hl, .inl ⟨e, ?_⟩⟩
    rw [exitImage, ha, plated_flip_apply]
    refine congrArg D.dartNumber ?_
    change PlateData.PlateDart.side (D.succ.symm (S.index k 0), 1) = _
    rw [S.succ_symm_index k (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · exact .inl ⟨m, hm, .inr ⟨e, by rw [exitImage, ha, plated_flip_apply]; rfl⟩⟩
  · obtain rfl : m = (S.out k).length - 1 := by
      by_contra hne
      refine hnot ((S.part k).next ((S.out k)[m + 1]'(by omega))) ?_ (hq₃ _ _)
      rw [e, ← hpair m (by omega), boundaryMate_boundaryMate]
    have hl : S.lakes k ≠ 0 := fun hl => hnot _ (by
      rw [e, ← hclose hl, boundaryMate_boundaryMate]) (hq₃ 0 hn)
    have hpos : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
    refine .inr ⟨hl, .inr ⟨e, ?_⟩⟩
    rw [exitImage, ha, plated_flip_apply]
    refine congrArg D.dartNumber ?_
    change PlateData.PlateDart.side (D.succ (S.index k ((S.out k).length - 1)), 3) = _
    rw [S.succ_index k _ (by omega), Nat.sub_add_cancel hn,
      Nat.mod_eq_of_lt (by omega : (S.out k).length < (S.out k).length + S.lakes k)]

/-- The dart beside a chain is an unmarked lake of a plate. -/
theorem exitImage_spec {x : Fin (S.part k).size} (hx : S.IsExit k x) :
    (C.plated D).kind (S.exitImage k x) = .lake ∧ (C.plated D).mark (S.exitImage k x) = false ∧
      ∀ d, d ∈ D.kept → S.exitImage k x ≠ S.old d := by
  have hn := S.length_pos k
  rcases S.exit_cases k hx with ⟨m, hm, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨hl, h⟩
  iterate 2
    refine ⟨?_, ?_, fun d hd => ?_⟩
    · rw [e, plated_kind_apply]; rfl
    · rw [e, plated_mark_apply]
      simp [plateMark, S.side_index k m hm]
    · rw [e, S.old_of_mem hd]
      simp
  have hpos : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  have hlt : (S.lakes k : ℕ) < 3 := (S.lakes k).isLt
  rcases h with ⟨-, e⟩ | ⟨-, e⟩
  · refine ⟨?_, ?_, fun d hd => ?_⟩
    · rw [e, plated_kind_apply]
      simp [plateKind, S.side_index_none k (S.len k - 1) (by omega) (by omega)]
    · rw [e, plated_mark_apply]
      change D.line (S.index k (S.len k - 1)) = false
      rw [S.line_index k _ (by omega)]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h2 : S.lakes k = 2
      · right
        rw [hlen, h2]
        omega
      · exact .inl h2
    · rw [e, S.old_of_mem hd]
      simp
  · refine ⟨?_, ?_, fun d hd => ?_⟩
    · rw [e, plated_kind_apply]
      simp [plateKind, S.side_index_none k (S.out k).length le_rfl (by omega)]
    · rw [e, plated_mark_apply]
      change D.line (D.succ.symm (S.index k (S.out k).length)) = false
      rw [S.succ_symm_index k (by omega), show (S.out k).length + S.len k - 1 =
        ((S.out k).length - 1) + S.len k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), S.line_index k _ (by omega)]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr (by omega)
    · rw [e, S.old_of_mem hd]
      simp

variable {k}

/-- A chain dart of a part is across from one kept dart. -/
theorem across_inj {l : Fin S.count} {x : Fin (S.part k).size} {y : Fin (S.part l).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k)) (hy : y ∈ (S.part l).quadDarts (S.out l))
    (h : S.across (S.emb k x) = S.across (S.emb l y)) : S.emb k x = S.emb l y :=
  C.glue.injective (S.old_inj (S.chain_dart k hx).2.1 (S.chain_dart l hy).2.1
    ((C.plated D).glue.injective h))

/-- A visible dart goes to the boundary. -/
theorem kind_outside_ne {d : Fin C.size} (h : S.IsVisible d) :
    (C.plated D).kind (S.outside d) ≠ .glued := by
  rcases h with ⟨hk, hd | ⟨k, x, hx, rfl⟩⟩
  · rwa [S.outside_of_mem hd, S.kind_old hd]
  · rw [outside_emb, (S.exitImage_spec k hx).1]
    exact nofun

/-- Visible lakes go to lakes. -/
theorem kind_outside {d : Fin C.size} (h : S.IsVisible d) :
    (C.plated D).kind (S.outside d) = C.kind d := by
  rcases h with ⟨hk, hd | ⟨k, x, hx, rfl⟩⟩
  · rw [S.outside_of_mem hd, S.kind_old hd]
  · rw [outside_emb, (S.exitImage_spec k hx).1, S.kind_emb_of_isOffChain hx.1]

/-- A visible dart goes to one with its mark. -/
theorem mark_outside {d : Fin C.size} (h : S.IsVisible d) :
    (C.plated D).mark (S.outside d) = C.mark d := by
  rcases h with ⟨hk, hd | ⟨k, x, hx, rfl⟩⟩
  · rw [S.outside_of_mem hd, S.mark_old hd]
  · rw [outside_emb, (S.exitImage_spec k hx).2.1, ← (S.chain_dart k hx.2).2.2.1]
    exact mark_eq_of_circleSetoid
      (S.circleSetoid_emb (circleSetoid_boundaryMate x))

/-- Visible darts go one to one. -/
theorem outside_inj {d e : Fin C.size} (hd : S.IsVisible d) (he : S.IsVisible e)
    (h : S.outside d = S.outside e) : d = e := by
  rcases hd with ⟨-, hd | ⟨k, x, hx, rfl⟩⟩ <;> rcases he with ⟨-, he | ⟨l, y, hy, rfl⟩⟩
  · rw [S.outside_of_mem hd, S.outside_of_mem he] at h
    exact S.old_inj hd he h
  · rw [S.outside_of_mem hd, outside_emb] at h
    exact absurd h.symm ((S.exitImage_spec l hy).2.2 d hd)
  · rw [S.outside_of_mem he, outside_emb] at h
    exact absurd h ((S.exitImage_spec k hx).2.2 e he)
  · rw [outside_emb, outside_emb] at h
    have hq := S.across_inj hx.2 hy.2 ((C.plated D).flip.injective h)
    obtain rfl := S.eq_of_emb_eq k l _ _ hq
    rw [(S.part k).boundaryMate.injective (S.emb_injective k hq)]

/-- A visible dart has its edge outside. -/
theorem edgeClass_of_isVisible {d : Fin C.size} (h : S.IsVisible d) :
    S.edgeClass d = edgeOf (S.outside d) := by
  rcases h with ⟨-, hd | ⟨k, x, hx, rfl⟩⟩
  · rw [edgeClass, outside, S.byPart_of_mem _ _ hd, S.byPart_of_mem _ _ hd]
  · rw [edgeClass, byPart_emb, outside_emb, exitImage, edgeOf_flip,
      S.partEdge_eq k hx.2 (circleSetoid_boundaryMate x)]

/-- Only visible darts of the boundary have their edges outside. -/
theorem isVisible_of_edgeClass {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (h : S.edgeClass d ≠ none) : S.IsVisible d := by
  by_cases hd : d ∈ D.kept
  · exact ⟨hk, .inl hd⟩
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  rw [edgeClass, byPart_emb, partEdge] at h
  obtain ⟨w, hw, hxw⟩ : ∃ w ∈ (S.part k).quadDarts (S.out k),
      circleSetoid (S.part k).flip (S.part k).glue x w := by
    by_contra hno
    rw [dif_neg hno] at h
    exact h rfl
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => hk (S.chain_dart k hq).1
  have hxk : (S.part k).kind x ≠ .glued := by rwa [S.kind_emb k x hq]
  have hwl := (S.chain_dart k hw).2.2.2
  have hwm : w = (S.part k).boundaryMate x :=
    (eq_or_eq_boundaryMate hxk (by simp [hwl]) hxw).resolve_left fun e => hq (e ▸ hw)
  have hxl : (S.part k).kind x = .lake := by
    have := (S.shape k).kind_mate w hwl
    rwa [hwm, boundaryMate_boundaryMate] at this
  exact ⟨hk, .inr ⟨k, x, ⟨⟨hxl, hq⟩, hwm ▸ hw⟩, rfl⟩⟩

/-- **Across an edge one stays visible, and the darts outside correspond.** -/
theorem boundaryMate_outside {d : Fin C.size} (h : S.IsVisible d) :
    S.IsVisible (C.boundaryMate d) ∧
      (C.plated D).boundaryMate (S.outside d) = S.outside (C.boundaryMate d) := by
  have hk := kind_boundaryMate_ne h.1
  have hc := (S.edgeClass_congr (circleSetoid_boundaryMate d)).symm.trans
    (S.edgeClass_of_isVisible h)
  have hv : S.IsVisible (C.boundaryMate d) :=
    S.isVisible_of_edgeClass hk (by rw [hc]; exact Option.some_ne_none _)
  refine ⟨hv, (eq_or_eq_boundaryMate (S.kind_outside_ne h) (S.kind_outside_ne hv) ?_
    |>.resolve_left fun e => boundaryMate_ne h.1 (S.outside_inj hv h e)).symm⟩
  rw [S.edgeClass_of_isVisible hv] at hc
  exact Setoid.symm' _ (Quotient.exact (Option.some.inj hc))

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
