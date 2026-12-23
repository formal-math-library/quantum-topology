/-
The lakes of plates over parts with their shape.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseEdge
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# The lakes of the plates

Each lake dart of a plate has one dart over it in its part, at an edge to the chain or first on a
line of marks, and round the vertices of the plate these follow one another as the darts of the
plate do.

## Main definitions

* `PatternedComplex.CollapseSetting.faceDart`, `PatternedComplex.CollapseSetting.lineDart`: the
  darts of the plates for faces and lines.
* `PatternedComplex.CollapseSetting.liftDart`: the dart over a dart of the complex with plates.

## Main results

* `PatternedComplex.CollapseSetting.liftDart_spec`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) (k : Fin S.count)

/-- A dart of an end at a side of the plate of a part. -/
noncomputable def coverDart (m : ℕ) (b : Bool) : Fin (C.plated D).size :=
  D.dartNumber (.cover (S.index k m) b)

/-- A dart of a side of the plate of a part. -/
noncomputable def sideDart (m : ℕ) (j : Fin 4) : Fin (C.plated D).size :=
  D.dartNumber (.side (S.index k m, j))

/-- The face of a side in lakes. -/
def sideFace (m : ℕ) : Fin 4 :=
  if m = (S.out k).length then 2 else 3

/-- A dart of the face of a plate with the given number. -/
noncomputable def faceDart (A : Fin 4) : Fin (C.plated D).size :=
  if A = 0 then S.coverDart k 0 false
  else if A = 1 then S.coverDart k 0 true
  else S.sideDart k ((S.out k).length + (A - 2 : ℕ)) 0

/-- The dart of a plate at the line between two faces, in the first. -/
noncomputable def lineDart (A B : Fin 4) : Fin (C.plated D).size :=
  if A = 0 then S.coverDart k ((S.out k).length + (B - 2 : ℕ)) false
  else if A = 1 then S.coverDart k ((S.out k).length + (B - 2 : ℕ)) true
  else if B = 0 then S.sideDart k ((S.out k).length + (A - 2 : ℕ)) 0
  else if B = 1 then S.sideDart k ((S.out k).length + (A - 2 : ℕ)) 2
  else if A = 2 then S.sideDart k (S.out k).length 1
  else S.sideDart k ((S.out k).length + 1) 3

/-- The first and the last region of a chain. -/
theorem head_last :
    (S.out k).head? = some ((S.out k)[0]'(S.length_pos k)) ∧
      (S.out k).getLast? = some ((S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt
        (S.length_pos k))) :=
  ⟨by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem],
    by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]⟩

/-- The dart over a dart of an end. -/
noncomputable def coverLift (m : ℕ) (b : Bool) : Fin (S.part k).size :=
  if h : m < (S.out k).length then (S.part k).boundaryMate
    (bif b then (S.part k).next ((S.part k).next (S.out k)[m]) else (S.out k)[m])
  else S.seg k (bif b then 1 else 0) (S.sideFace k m)

/-- The dart over a dart of a side. -/
noncomputable def sideLift (m : ℕ) : Fin 4 → Fin (S.part k).size :=
  ![S.seg k (S.sideFace k m) 0,
    if m + 1 < S.len k then S.seg k 2 3
      else (S.part k).boundaryMate ((S.part k).next ((S.out k)[0]'(S.length_pos k))),
    S.seg k (S.sideFace k m) 1,
    if m = (S.out k).length then (S.part k).boundaryMate ((S.part k).next ((S.part k).next
        ((S.part k).next ((S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt
          (S.length_pos k))))))
      else S.seg k 3 2]

/-- The part of a side. -/
noncomputable def sidePart (i : Fin D.sides) : Fin S.count :=
  (S.exists_index i).choose

/-- The place of a side in its block. -/
noncomputable def sidePlace (i : Fin D.sides) : ℕ :=
  (S.exists_index i).choose_spec.choose

/-- **The dart over a dart of the complex with plates.** -/
noncomputable def liftDart (e : Fin (C.plated D).size) : Fin C.size :=
  match D.dartNumber.symm e with
  | .old d => d
  | .cover i b => S.emb (S.sidePart i) (S.coverLift (S.sidePart i) (S.sidePlace i) b)
  | .side (i, j) => S.emb (S.sidePart i) (S.sideLift (S.sidePart i) (S.sidePlace i) j)

/-- A kept dart is over itself. -/
theorem liftDart_old {d : Fin C.size} (h : d ∈ D.kept) : S.liftDart (S.old d) = d := by
  rw [liftDart, S.old_of_mem h, Equiv.symm_apply_apply]

/-- The dart over a dart of an end by its place. -/
theorem liftDart_coverDart {m : ℕ} (hm : m < S.len k) (b : Bool) :
    S.liftDart (S.coverDart k m b) = S.emb k (S.coverLift k m b) := by
  obtain ⟨hlt, he⟩ := (S.exists_index (S.index k m)).choose_spec.choose_spec
  obtain ⟨e₁, e₂⟩ := S.index_inj _ _ _ _ hlt hm he
  rw [liftDart, coverDart, Equiv.symm_apply_apply]
  change S.emb (S.exists_index (S.index k m)).choose
    (S.coverLift _ (S.exists_index (S.index k m)).choose_spec.choose b) = _
  rw [e₂]
  generalize (S.exists_index (S.index k m)).choose = l at e₁ ⊢
  subst e₁
  rfl

/-- The dart over a dart of a side by its place. -/
theorem liftDart_sideDart {m : ℕ} (hm : m < S.len k) (j : Fin 4) :
    S.liftDart (S.sideDart k m j) = S.emb k (S.sideLift k m j) := by
  obtain ⟨hlt, he⟩ := (S.exists_index (S.index k m)).choose_spec.choose_spec
  obtain ⟨e₁, e₂⟩ := S.index_inj _ _ _ _ hlt hm he
  rw [liftDart, sideDart, Equiv.symm_apply_apply]
  change S.emb (S.exists_index (S.index k m)).choose
    (S.sideLift _ (S.exists_index (S.index k m)).choose_spec.choose j) = _
  rw [e₂]
  generalize (S.exists_index (S.index k m)).choose = l at e₁ ⊢
  subst e₁
  rfl

/-- Along an end one stays in one face, forwards and backwards. -/
theorem sameRegion_coverDart {m : ℕ} (hm : m < S.len k) (b : Bool) :
    (C.plated D).SameRegion (S.coverDart k 0 b) (S.coverDart k m b) := by
  induction m with
  | zero => exact Perm.SameCycle.refl _ _
  | succ m ih =>
    refine (ih (by omega)).trans ?_
    have hs : D.succ (S.index k m) = S.index k (m + 1) := by
      rw [S.succ_index k m (by unfold len at hm; omega),
        Nat.mod_eq_of_lt (by unfold len at hm; exact hm)]
    cases b
    · refine ⟨1, ?_⟩
      rw [zpow_one, coverDart, coverDart, plated_next_apply, ← hs]
      rfl
    · refine Perm.SameCycle.symm ⟨1, ?_⟩
      rw [zpow_one, coverDart, coverDart, plated_next_apply]
      change D.dartNumber (.cover (D.succ.symm (S.index k (m + 1))) true) = _
      rw [← hs, Equiv.symm_apply_apply]

/-- Round a side one stays in one face. -/
theorem sameRegion_sideDart (m : ℕ) (j : Fin 4) :
    (C.plated D).SameRegion (S.sideDart k m 0) (S.sideDart k m j) := by
  have step : ∀ i : Fin 4, (C.plated D).SameRegion (S.sideDart k m i) (S.sideDart k m (i - 1)) :=
    fun i => ⟨1, by rw [zpow_one, sideDart, sideDart, plated_next_apply]; rfl⟩
  fin_cases j
  · exact Perm.SameCycle.refl _ _
  · exact (step 0).trans ((step 3).trans (step 2))
  · exact (step 0).trans (step 3)
  · exact step 0

/-- The faces with a line between them. -/
theorem isPlateLine_cases {l : Fin 3} {A B : Fin 4} (h : IsPlateLine l A B) :
    (l = 1 ∧ ((A = 0 ∧ B = 2) ∨ (A = 2 ∧ B = 0) ∨ (A = 1 ∧ B = 2) ∨ (A = 2 ∧ B = 1))) ∨
      (l = 2 ∧ ((A = 0 ∧ B = 2) ∨ (A = 2 ∧ B = 0) ∨ (A = 1 ∧ B = 2) ∨ (A = 2 ∧ B = 1) ∨
        (A = 0 ∧ B = 3) ∨ (A = 3 ∧ B = 0) ∨ (A = 1 ∧ B = 3) ∨ (A = 3 ∧ B = 1) ∨
        (A = 2 ∧ B = 3) ∨ (A = 3 ∧ B = 2))) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  fin_cases l <;> fin_cases A <;> fin_cases B <;> simp_all

/-- **The darts of lines are marked lakes, paired by the flip.** -/
theorem lineDart_spec {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    (C.plated D).kind (S.lineDart k A B) = .lake ∧
      (C.plated D).mark (S.lineDart k A B) = true ∧
      (C.plated D).flip (S.lineDart k A B) = S.lineDart k B A := by
  have hn := S.length_pos k
  have hl0 : 0 < (S.lakes k : ℕ) := by
    rcases isPlateLine_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  have h₀ : D.side (S.index k (S.out k).length) = none :=
    S.side_index_none k _ le_rfl (by omega)
  have h₁ : S.lakes k = 2 → D.side (S.index k ((S.out k).length + 1)) = none := fun e =>
    S.side_index_none k _ (by omega) (by simp [e])
  have hline : S.lakes k = 2 → D.line (S.index k (S.out k).length) = true := fun e => by
    rw [S.line_index k _ (by omega)]; simp [e]
  have hs : S.lakes k = 2 → D.succ (S.index k (S.out k).length) =
      S.index k ((S.out k).length + 1) := fun e => by
    rw [S.succ_index k _ (by omega), Nat.mod_eq_of_lt (by simp [e])]
  have hs' : S.lakes k = 2 → D.succ.symm (S.index k ((S.out k).length + 1)) =
      S.index k (S.out k).length := fun e => by rw [← hs e, Equiv.symm_apply_apply]
  rcases isPlateLine_cases h with ⟨e, h⟩ | ⟨e, h⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [lineDart, coverDart, sideDart, plateKind, plateMark, plateFlip, h₀]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [lineDart, coverDart, sideDart, plateKind, plateMark, plateFlip, h₀, h₁ e, hline e,
        hs e, hs' e]

/-- The dart of a line is opposite to that of the reversed line. -/
theorem boundaryMate_lineDart {A B : Fin 4} (h : IsPlateLine (S.lakes k) A B) :
    (C.plated D).boundaryMate (S.lineDart k A B) = S.lineDart k B A := by
  have h' : IsPlateLine (S.lakes k) B A :=
    ⟨h.1.symm, fun e => h.2.1 ⟨e.2, e.1⟩, h.2.2.2, h.2.2.1⟩
  obtain ⟨hk, -, hf⟩ := S.lineDart_spec k h
  rw [boundaryMate_eq_flip (by rw [hk]; exact nofun)
    (by rw [hf, (S.lineDart_spec k h').1]; exact nofun), hf]

/-- What is over a lake dart `p` of the plate of a part, and what follows it. -/
def IsLiftAt (p : Fin (C.plated D).size) (y z : Fin (S.part k).size) : Prop :=
  S.liftDart p = S.emb k y ∧ S.liftDart ((C.plated D).next p) = S.emb k z ∧
    (S.part k).IsOffChain (S.out k) y ∧
    (C.plated D).SameRegion (S.faceDart k (S.face k y)) p ∧
    ((S.IsExit k y ∧ S.exitImage k y = p ∧ (S.part k).Sector ((S.part k).boundaryMate y) z) ∨
      ∃ A B, IsPlateLine (S.lakes k) A B ∧ y = S.seg k A B ∧ S.lineDart k A B = p ∧
        (S.part k).Sector (S.seg k B A) z)

/-- Over the near end of a plate. -/
theorem exists_isLiftAt_near {m : ℕ} (hm : m < S.len k) :
    ∃ y z, S.IsLiftAt k (S.coverDart k m false) y z := by
  have h := S.shape k
  have hn := S.length_pos k
  obtain ⟨hhead, hlast⟩ := S.head_last k
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  have hlt : (S.lakes k : ℕ) < 3 := (S.lakes k).isLt
  have hnext : (C.plated D).next (S.coverDart k m false) =
      S.coverDart k ((m + 1) % S.len k) false := by
    rw [coverDart, coverDart, plated_next_apply]
    change D.dartNumber (.cover (D.succ (S.index k m)) false) = _
    rw [S.succ_index k m hm]
    rfl
  have hmod : (m + 1) % S.len k < S.len k := Nat.mod_lt _ (by omega)
  refine ⟨S.coverLift k m false, S.coverLift k ((m + 1) % S.len k) false,
    S.liftDart_coverDart k hm _, by rw [hnext, S.liftDart_coverDart k hmod], ?_⟩
  by_cases hmn : m < (S.out k).length
  · obtain ⟨⟨hoff, hface⟩, -⟩ := h.face_ends _ (List.getElem_mem hmn)
    have eq₀ : S.coverLift k m false = (S.part k).boundaryMate (S.out k)[m] := dif_pos hmn
    have hexit : S.IsExit k (S.coverLift k m false) := eq₀ ▸ ⟨hoff, by
      rw [boundaryMate_boundaryMate]
      exact mem_quadDarts.2 ⟨_, List.getElem_mem hmn, .inl rfl⟩⟩
    refine ⟨hexit.1, ?_, .inl ⟨hexit, ?_, ?_⟩⟩
    · rw [eq₀, hface, faceDart, if_pos rfl]
      exact S.sameRegion_coverDart k hm false
    · rw [exitImage, eq₀, boundaryMate_boundaryMate,
        S.across_of_isCorner (S.isCorner_out k hmn).2.2.1, plated_flip_apply]
      rfl
    · rw [eq₀, boundaryMate_boundaryMate]
      by_cases hmn' : m + 1 < (S.out k).length
      · have eq₀' : (m + 1) % S.len k = m + 1 := Nat.mod_eq_of_lt (by omega)
        rw [eq₀', coverLift, dif_pos hmn']
        exact (h.junction _ _ (.inl (List.mem_iff_getElem.2
          ⟨m, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩))).1
      · obtain rfl : m = (S.out k).length - 1 := by omega
        by_cases hl : S.lakes k = 0
        · have eq₀' : ((S.out k).length - 1 + 1) % S.len k = 0 := by
            rw [hlen, hl, Nat.sub_add_cancel hn]; simp
          rw [eq₀', coverLift, dif_pos hn]
          exact (h.junction _ _ (.inr ⟨hl, hlast, hhead⟩)).1
        · have hpos : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
          rw [Nat.sub_add_cancel hn, Nat.mod_eq_of_lt (by omega : (S.out k).length < S.len k),
            coverLift, dif_neg (lt_irrefl _)]
          simpa [sideFace] using (h.last hl _ hlast).1
  · have hl : S.lakes k ≠ 0 := fun hl => by simp [hl] at hlen; omega
    have hline : IsPlateLine (S.lakes k) 0 (S.sideFace k m) := by
      rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with hc | hc <;>
        rw [hc] at hlen ⊢ <;> simp at hlen
      · obtain rfl : m = (S.out k).length := by omega
        simp [sideFace, IsPlateLine]
      · rcases (show m = (S.out k).length ∨ m = (S.out k).length + 1 by omega) with rfl | rfl <;>
          simp [sideFace, IsPlateLine]
    have eq₀ : S.coverLift k m false = S.seg k 0 (S.sideFace k m) := dif_neg hmn
    obtain ⟨-, ⟨hoff, hface⟩, -⟩ := h.seg_spec _ _ hline
    refine ⟨eq₀ ▸ hoff, ?_, .inr ⟨0, S.sideFace k m, hline, eq₀, ?_, ?_⟩⟩
    · rw [eq₀, hface, faceDart, if_pos rfl]
      exact S.sameRegion_coverDart k hm false
    · rw [lineDart, if_pos rfl]
      congr 1
      rcases eq_or_ne m (S.out k).length with rfl | hne
      · simp [sideFace]
      · simp [sideFace, hne]; omega
    · rcases (show (m = (S.out k).length ∧ S.lakes k = 1) ∨
          (m = (S.out k).length ∧ S.lakes k = 2) ∨
          (m = (S.out k).length + 1 ∧ S.lakes k = 2) by
        rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with hc | hc <;>
          simp [hc] at hlen ⊢ <;> omega) with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · have eq₀' : ((S.out k).length + 1) % S.len k = 0 := by simp [hlen, hc]
        rw [eq₀', coverLift, dif_pos hn]
        simpa [sideFace, firstSide, hc] using (h.first hl _ hhead).2.1
      · have eq₀' : ((S.out k).length + 1) % S.len k = (S.out k).length + 1 :=
          Nat.mod_eq_of_lt (by simp [hlen, hc])
        rw [eq₀', coverLift, dif_neg (by omega)]
        simpa [sideFace] using (h.between hc).1.2.1
      · have eq₀' : ((S.out k).length + 1 + 1) % S.len k = 0 := by simp [hlen, hc]
        rw [eq₀', coverLift, dif_pos hn]
        simpa [sideFace, firstSide, hc] using (h.first hl _ hhead).2.1

/-- Over the far end of a plate. -/
theorem exists_isLiftAt_far {m : ℕ} (hm : m < S.len k) :
    ∃ y z, S.IsLiftAt k (S.coverDart k m true) y z := by
  have h := S.shape k
  have hn := S.length_pos k
  obtain ⟨hhead, hlast⟩ := S.head_last k
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  have hlt : (S.lakes k : ℕ) < 3 := (S.lakes k).isLt
  have hnext : (C.plated D).next (S.coverDart k m true) =
      S.coverDart k ((m + S.len k - 1) % S.len k) true := by
    rw [coverDart, coverDart, plated_next_apply]
    change D.dartNumber (.cover (D.succ.symm (S.index k m)) true) = _
    rw [S.succ_symm_index k hm]
  have hmod : (m + S.len k - 1) % S.len k < S.len k := Nat.mod_lt _ (by omega)
  refine ⟨S.coverLift k m true, S.coverLift k ((m + S.len k - 1) % S.len k) true,
    S.liftDart_coverDart k hm _, by rw [hnext, S.liftDart_coverDart k hmod], ?_⟩
  by_cases hmn : m < (S.out k).length
  · obtain ⟨-, hoff, hface⟩ := h.face_ends _ (List.getElem_mem hmn)
    have eq₀ : S.coverLift k m true = (S.part k).boundaryMate
        ((S.part k).next ((S.part k).next (S.out k)[m])) := dif_pos hmn
    have hexit : S.IsExit k (S.coverLift k m true) := eq₀ ▸ ⟨hoff, by
      rw [boundaryMate_boundaryMate]
      exact mem_quadDarts.2 ⟨_, List.getElem_mem hmn, .inr (.inr (.inl rfl))⟩⟩
    refine ⟨hexit.1, ?_, .inl ⟨hexit, ?_, ?_⟩⟩
    · rw [eq₀, hface, faceDart, if_neg (by decide), if_pos rfl]
      exact S.sameRegion_coverDart k hm true
    · rw [exitImage, eq₀, boundaryMate_boundaryMate, S.emb_next, S.emb_next,
        S.across_of_isCorner (S.isCorner_out k hmn).2.2.2.2.1, plated_flip_apply]
      rfl
    · rw [eq₀, boundaryMate_boundaryMate]
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · by_cases hl : S.lakes k = 0
        · have eq₀' : (0 + S.len k - 1) % S.len k = (S.out k).length - 1 := by
            rw [Nat.mod_eq_of_lt (by omega), hlen, hl]; simp
          rw [eq₀', coverLift, dif_pos (by omega)]
          exact (h.junction _ _ (.inr ⟨hl, hlast, hhead⟩)).2
        · have hpos : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun h0 => hl (Fin.ext h0)
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), coverLift, dif_neg (by omega)]
          have hside : S.sideFace k (S.len k - 1) = firstSide (S.lakes k) := by
            rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with hc | hc <;>
              simp [sideFace, firstSide, hlen, hc]
          rw [show (bif true then 1 else 0 : Fin 4) = 1 from rfl, hside]
          exact (h.first hl _ hhead).2.2.1
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have eq₀' : (j + 1 + S.len k - 1) % S.len k = j := by
          rw [show j + 1 + S.len k - 1 = j + S.len k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [eq₀', coverLift, dif_pos (by omega)]
        exact (h.junction _ _ (.inl (List.mem_iff_getElem.2
          ⟨j, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩))).2
  · have hl : S.lakes k ≠ 0 := fun hl => by simp [hl] at hlen; omega
    have hline : IsPlateLine (S.lakes k) 1 (S.sideFace k m) := by
      rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with hc | hc <;>
        rw [hc] at hlen ⊢ <;> simp at hlen
      · obtain rfl : m = (S.out k).length := by omega
        simp [sideFace, IsPlateLine]
      · rcases (show m = (S.out k).length ∨ m = (S.out k).length + 1 by omega) with rfl | rfl <;>
          simp [sideFace, IsPlateLine]
    have eq₀ : S.coverLift k m true = S.seg k 1 (S.sideFace k m) := dif_neg hmn
    obtain ⟨-, ⟨hoff, hface⟩, -⟩ := h.seg_spec _ _ hline
    refine ⟨eq₀ ▸ hoff, ?_, .inr ⟨1, S.sideFace k m, hline, eq₀, ?_, ?_⟩⟩
    · rw [eq₀, hface, faceDart, if_neg (by decide), if_pos rfl]
      exact S.sameRegion_coverDart k hm true
    · rw [lineDart, if_neg (by decide), if_pos rfl]
      congr 1
      rcases eq_or_ne m (S.out k).length with rfl | hne
      · simp [sideFace]
      · simp [sideFace, hne]; omega
    · rcases eq_or_ne m (S.out k).length with rfl | hne
      · have eq₀' : ((S.out k).length + S.len k - 1) % S.len k = (S.out k).length - 1 := by
          rw [show (S.out k).length + S.len k - 1 = (S.out k).length - 1 + S.len k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [eq₀', coverLift, dif_pos (by omega)]
        simpa [sideFace] using (h.last hl _ hlast).2.2.2
      · have hc : S.lakes k = 2 := by
          rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with hc | hc
          · simp [hc] at hlen; omega
          · exact hc
        obtain rfl : m = (S.out k).length + 1 := by simp [hc] at hlen; omega
        have eq₀' : ((S.out k).length + 1 + S.len k - 1) % S.len k = (S.out k).length := by
          rw [show (S.out k).length + 1 + S.len k - 1 = (S.out k).length + S.len k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [eq₀', coverLift, dif_neg (lt_irrefl _)]
        simpa [sideFace] using (h.between hc).2.2.1

/-- **Over the ends of a plate.** -/
theorem exists_isLiftAt_cover {m : ℕ} (hm : m < S.len k) (b : Bool) :
    ∃ y z, S.IsLiftAt k (S.coverDart k m b) y z := by
  cases b
  exacts [S.exists_isLiftAt_near k hm, S.exists_isLiftAt_far k hm]

/-- What lies over a dart of a side in lakes. -/
private def IsSideLift (m : ℕ) (j : Fin 4) : Prop :=
  (S.part k).IsOffChain (S.out k) (S.sideLift k m j) ∧
    (C.plated D).SameRegion (S.faceDart k (S.face k (S.sideLift k m j))) (S.sideDart k m j) ∧
    ((S.IsExit k (S.sideLift k m j) ∧ S.exitImage k (S.sideLift k m j) = S.sideDart k m j ∧
        (S.part k).Sector ((S.part k).boundaryMate (S.sideLift k m j))
          (S.sideLift k m (j - 1))) ∨
      ∃ A B, IsPlateLine (S.lakes k) A B ∧ S.sideLift k m j = S.seg k A B ∧
        S.lineDart k A B = S.sideDart k m j ∧
        (S.part k).Sector (S.seg k B A) (S.sideLift k m (j - 1)))

/-- A side dart over the first of a line. -/
private theorem isSideLift_seg {m : ℕ} {j : Fin 4} {A B : Fin 4}
    (hface : (C.plated D).SameRegion (S.faceDart k (S.sideFace k m)) (S.sideDart k m j))
    (hline : IsPlateLine (S.lakes k) A B) (hA : A = S.sideFace k m)
    (e : S.sideLift k m j = S.seg k A B) (hp : S.lineDart k A B = S.sideDart k m j)
    (hsec : (S.part k).Sector (S.seg k B A) (S.sideLift k m (j - 1))) : S.IsSideLift k m j := by
  obtain ⟨-, ⟨hoff, hfy⟩, -⟩ := (S.shape k).seg_spec _ _ hline
  refine ⟨e ▸ hoff, ?_, .inr ⟨A, B, hline, e, hp, hsec⟩⟩
  rw [e, hfy, hA]
  exact hface

/-- A side dart at an edge to the chain. -/
private theorem isSideLift_exit {m : ℕ} {j : Fin 4} {w : Fin (S.part k).size}
    (hface : (C.plated D).SameRegion (S.faceDart k (S.sideFace k m)) (S.sideDart k m j))
    (hw : w ∈ (S.part k).quadDarts (S.out k))
    (hoff : (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate w))
    (hfy : S.face k ((S.part k).boundaryMate w) = S.sideFace k m)
    (e : S.sideLift k m j = (S.part k).boundaryMate w)
    (hp : (C.plated D).flip (S.across (S.emb k w)) = S.sideDart k m j)
    (hsec : (S.part k).Sector w (S.sideLift k m (j - 1))) : S.IsSideLift k m j := by
  refine ⟨e ▸ hoff, ?_, .inl ⟨e ▸ ⟨hoff, ?_⟩, ?_, ?_⟩⟩
  · rw [e, hfy]; exact hface
  · rwa [boundaryMate_boundaryMate]
  · rw [exitImage, e, boundaryMate_boundaryMate]; exact hp
  · rw [e, boundaryMate_boundaryMate]; exact hsec

/-- The darts across the two open ends of a chain are darts of the sides next to it. -/
private theorem flip_across_seams (hn : 0 < (S.out k).length) (hl : S.lakes k ≠ 0) :
    (C.plated D).flip (S.across (S.emb k ((S.part k).next (S.out k)[0]))) =
      S.sideDart k (S.len k - 1) 1 ∧
    (C.plated D).flip (S.across (S.emb k ((S.part k).next ((S.part k).next
      ((S.part k).next ((S.out k)[(S.out k).length - 1]'(Nat.sub_one_lt_of_lt hn))))))) =
      S.sideDart k (S.out k).length 3 := by
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  have hl' : 0 < (S.lakes k : ℕ) := Nat.pos_of_ne_zero fun e => hl (Fin.ext e)
  have hz := Nat.sub_one_lt_of_lt hn
  refine ⟨?_, ?_⟩
  · rw [S.emb_next, S.across_of_isCorner (S.isCorner_out k hn).2.2.2.1, plated_flip_apply]
    refine congrArg D.dartNumber ?_
    change PlateData.PlateDart.side (D.succ.symm (S.index k 0), 1) = _
    rw [S.succ_symm_index k (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [S.emb_next, S.emb_next, S.emb_next,
      S.across_of_isCorner (S.isCorner_out k hz).2.2.2.2.2, plated_flip_apply]
    refine congrArg D.dartNumber ?_
    change PlateData.PlateDart.side (D.succ (S.index k ((S.out k).length - 1)), 3) = _
    rw [S.succ_index k _ (by omega), Nat.sub_add_cancel hn,
      Nat.mod_eq_of_lt (by omega)]

/-- **Over the sides of a plate that are lakes.** -/
theorem exists_isLiftAt_side {m : ℕ} (hm : m < S.len k) (hmn : (S.out k).length ≤ m) (j : Fin 4) :
    ∃ y z, S.IsLiftAt k (S.sideDart k m j) y z := by
  have h := S.shape k
  have hn := S.length_pos k
  obtain ⟨hhead, hlast⟩ := S.head_last k
  have hlen : S.len k = (S.out k).length + S.lakes k := rfl
  have hnext : (C.plated D).next (S.sideDart k m j) = S.sideDart k m (j - 1) := by
    rw [sideDart, sideDart, plated_next_apply]
    rfl
  refine ⟨S.sideLift k m j, S.sideLift k m (j - 1), S.liftDart_sideDart k hm _,
    by rw [hnext, S.liftDart_sideDart k hm], ?_⟩
  obtain ⟨hl, hcase⟩ : S.lakes k ≠ 0 ∧ ((m = (S.out k).length ∧ S.lakes k = 1) ∨
      (m = (S.out k).length ∧ S.lakes k = 2) ∨ (m = (S.out k).length + 1 ∧ S.lakes k = 2)) := by
    have hl : S.lakes k ≠ 0 := fun hl => by simp [hl] at hlen; omega
    refine ⟨hl, ?_⟩
    rcases (by decide : ∀ l : Fin 3, l ≠ 0 → l = 1 ∨ l = 2) _ hl with e | e <;>
      simp [e] at hlen ⊢ <;> omega
  have hface : (C.plated D).SameRegion (S.faceDart k (S.sideFace k m)) (S.sideDart k m j) := by
    have e : S.faceDart k (S.sideFace k m) = S.sideDart k m 0 := by
      rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [faceDart, sideFace]
    rw [e]
    exact S.sameRegion_sideDart k m j
  have hseg := fun {A B : Fin 4} => S.isSideLift_seg k (A := A) (B := B) hface
  have hexit := fun {w : Fin (S.part k).size} => S.isSideLift_exit k (w := w) hface
  have hz := Nat.sub_one_lt_of_lt hn
  obtain ⟨⟨ha, hfa⟩, hzo, hfz⟩ := h.face_seams hl _ hhead _ hlast
  obtain ⟨f₁, f₂, f₃, f₄⟩ := h.first hl _ hhead
  obtain ⟨l₁, l₂, l₃, l₄⟩ := h.last hl _ hlast
  have hwa : (S.part k).next (S.out k)[0] ∈ (S.part k).quadDarts (S.out k) :=
    mem_quadDarts.2 ⟨_, List.getElem_mem hn, .inr (.inl rfl)⟩
  have hwz : (S.part k).next ((S.part k).next ((S.part k).next
      ((S.out k)[(S.out k).length - 1]'hz))) ∈ (S.part k).quadDarts (S.out k) :=
    mem_quadDarts.2 ⟨_, List.getElem_mem hz, .inr (.inr (.inr rfl))⟩
  obtain ⟨hflipA, hflipZ⟩ := S.flip_across_seams k hn hl
  rcases hcase with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · have hlast' : (S.out k).length + 1 = S.len k := by simp [hlen, e]
    simp only [e, firstSide, Matrix.cons_val_one, Matrix.cons_val_zero] at hfa f₁ f₂ f₃ f₄
    fin_cases j
    · refine hseg (A := 2) (B := 0) (by rw [e]; simp [IsPlateLine]) (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift] using l₂
    · refine hexit hwa ha (by rw [hfa]; simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, hlast']
      · simpa [← hlast'] using hflipA
      · simpa [sideLift, sideFace] using f₁
    · refine hseg (A := 2) (B := 1) (by rw [e]; simp [IsPlateLine]) (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift, hlast'] using f₄
    · refine hexit hwz hzo (by rw [hfz]; simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift]
      · simpa using hflipZ
      · simpa [sideLift, sideFace] using l₃
  · have hlt : (S.out k).length + 1 < S.len k := by simp [hlen, e]
    obtain ⟨⟨b₁, b₂, b₃⟩, b₄, b₅, b₆⟩ := h.between e
    fin_cases j
    · refine hseg (A := 2) (B := 0) (by rw [e]; simp [IsPlateLine]) (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift] using l₂
    · refine hseg (A := 2) (B := 3) (by rw [e]; simp [IsPlateLine]) (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, hlt]
      · simp [lineDart]
      · simpa [sideLift, sideFace] using b₁
    · refine hseg (A := 2) (B := 1) (by rw [e]; simp [IsPlateLine]) (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift, hlt] using b₆
    · refine hexit hwz hzo (by rw [hfz]; simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift]
      · simpa using hflipZ
      · simpa [sideLift, sideFace] using l₃
  · have hlast' : (S.out k).length + 1 + 1 = S.len k := by simp [hlen, e]
    have hne : (S.out k).length + 1 ≠ (S.out k).length := by omega
    simp only [e, firstSide, Matrix.cons_val] at hfa f₁ f₂ f₃ f₄
    obtain ⟨⟨b₁, b₂, b₃⟩, b₄, b₅, b₆⟩ := h.between e
    fin_cases j
    · refine hseg (A := 3) (B := 0) (by rw [e]; simp [IsPlateLine])
        (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift] using b₃
    · refine hexit hwa ha (by rw [hfa]; simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, hlast']
      · simpa [← hlast'] using hflipA
      · simpa [sideLift, sideFace] using f₁
    · refine hseg (A := 3) (B := 1) (by rw [e]; simp [IsPlateLine])
        (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift, sideFace]
      · simp [lineDart]
      · simpa [sideLift, hlast'] using f₄
    · refine hseg (A := 3) (B := 2) (by rw [e]; simp [IsPlateLine])
        (by simp [sideFace]) ?_ ?_ ?_
      · simp [sideLift]
      · simp [lineDart]
      · simpa [sideLift, sideFace] using b₄

/-- **Over the darts of the boundary with plates**: a kept dart, or a lake of a plate. -/
theorem liftDart_spec {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    (∃ d ∈ D.kept, S.old d = e) ∨
      ((C.plated D).kind e = .lake ∧ ∃ k y z, S.IsLiftAt k e y z) := by
  obtain ⟨v, rfl⟩ := D.dartNumber.surjective e
  rcases v with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · exact .inl ⟨d, hd, S.old_of_mem hd⟩
  · obtain ⟨k, m, hm, rfl⟩ := S.exists_index i
    have hmn : (S.out k).length ≤ m := by
      by_contra hlt
      exact he (by simp [plateKind, S.side_index k m (by omega)])
    refine .inr ⟨by simp [plateKind, S.side_index_none k m hmn hm], k, ?_⟩
    exact S.exists_isLiftAt_side k hm hmn j
  · obtain ⟨k, m, hm, rfl⟩ := S.exists_index i
    exact .inr ⟨by simp [plateKind], k, S.exists_isLiftAt_cover k hm b⟩

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
