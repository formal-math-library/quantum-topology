/-
Namings of parts of a named summand.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LeastNaming
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Exchange
import Canon.Lemmas.NormalSurfaces.Haken.LeastConnected

/-!
# Namings of parts

A union of pieces of a named summand is named by keeping those named pieces, arcs and points
whose sheet of the summand is in it.  On every edge the three names keep the same numbers of
sheets, so the part crosses the rest no more than the summand does.

## Main results

* `LowDimensionalTopology.Tower.exists_subNaming`: the naming of a part.
-/

open Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Haken.Naming

namespace LowDimensionalTopology.Tower

/-- The kept sheets among the first named ones are those kept among their numbers. -/
theorem count_kept (u : ℕ → Bool) (Q : ℕ → Bool) (n : ℕ) :
    Nat.count (fun i => (u i && Q (Nat.count (fun j => u j = true) i)) = true) n =
      Nat.count (fun i => Q i = true) (Nat.count (fun j => u j = true) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    cases h : u n <;> simp [Nat.count_succ]

/-- A count below two numbers differs by at most their difference. -/
theorem dist_count_le (Q : ℕ → Bool) (a b : ℕ) :
    Nat.dist (Nat.count (fun i => Q i = true) a) (Nat.count (fun i => Q i = true) b) ≤
      Nat.dist a b := by
  wlog h : a ≤ b generalizing a b
  · rw [Nat.dist_comm, Nat.dist_comm a b]
    exact this b a (le_of_not_ge h)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hmono := Nat.count_monotone (fun i => Q i = true) h
  rw [Nat.dist_eq_sub_of_le hmono, Nat.dist_eq_sub_of_le h, Nat.count_add]
  have := Nat.count_le (p := fun k => Q (a + k) = true) (n := d)
  omega

/-- Stacks that keep one set of numbers cross no more. -/
theorem stackDefect_kept_le {u v u' v' : ℕ → Bool} {n : ℕ} (Q : ℕ → Bool)
    (hu : ∀ i < n, u' i = (u i && Q (Nat.count (fun j => u j = true) i)))
    (hv : ∀ i < n, v' i = (v i && Q (Nat.count (fun j => v j = true) i))) :
    stackDefect u' v' n ≤ stackDefect u v n := by
  refine Finset.sum_le_sum fun g hg => ?_
  have hg' : g ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hg)
  rw [count_congr fun i hi => hu i (hi.trans_le hg'),
    count_congr fun i hi => hv i (hi.trans_le hg'), count_kept, count_kept]
  exact dist_count_le Q _ _

variable {τ : Type} {g : TetrahedralGluing τ} {x z : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The names that keep a set of flags of the summand. -/
def keptName (P : CellFlag z → Bool) (m : CellFlag x → Bool) (φ : CellFlag x) : Bool :=
  m φ && if h : flagHeight m φ / 2 < edgeCount z φ.edge then P (summandFlag φ (flagHeight m φ) h)
    else false

/-- The kept numbers on an edge. -/
def keptPlace (P : CellFlag z → Bool) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (j : ℕ) : Bool :=
  if h : j < edgeCount z o then P (flagAt z o c hca hcb j h) else false

/-- **The kept names along an edge.** -/
theorem edgeStack_keptName (hz : N.IsSummand z) (P : CellFlag z → Bool) (s : Fin 3)
    (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1) (hcb : c ≠ o.1.2.2) {k : ℕ}
    (hk : k < edgeCount x o) :
    edgeStack (keptName P (N.names s)) o c hca hcb k =
      (edgeStack (N.names s) o c hca hcb k && keptPlace P o c hca hcb
        (Nat.count (fun i => edgeStack (N.names s) o c hca hcb i = true) k)) := by
  set u := edgeStack (N.names s) o c hca hcb with hu
  rw [edgeStack, dif_pos hk, keptName]
  have hm : N.names s (flagAt x o c hca hcb k hk) = u k := by rw [hu, edgeStack, dif_pos hk]
  rw [hm]
  cases huk : u k
  · simp
  simp only [Bool.true_and]
  have htot := hz.count_names s o c hca hcb
  rw [← hu] at htot
  have hlt : Nat.count (fun i => u i = true) k < edgeCount z o := by
    have h1 := Nat.count_monotone (fun i => u i = true) (Nat.succ_le_of_lt hk)
    rw [Nat.count_succ, if_pos huk] at h1
    omega
  rw [keptPlace, dif_pos hlt]
  by_cases hc : k < arcSum x (o.1.1, c) o.1.2.1
  · have hh : flagHeight (N.names s) (flagAt x o c hca hcb k hk) / 2 =
        Nat.count (fun i => u i = true) k := by
      rw [flagAt_of_lt o c hca hcb k hk hc]
      show stackHeight u k / 2 = _
      rw [stackHeight, Nat.count_succ, if_pos huk]
      omega
    have he : (flagAt x o c hca hcb k hk).edge = o ∧ (flagAt x o c hca hcb k hk).face = c := by
      rw [flagAt_of_lt o c hca hcb k hk hc]
      exact ⟨rfl, rfl⟩
    rw [dif_pos (by rw [hh, he.1]; exact hlt)]
    exact congrArg P (flagAt_congr he.1 he.2 hh)
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb k hk hc
    have hop := oppositeIndex_lt hk
    have hh : flagHeight (N.names s) (flagAt x o c hca hcb k hk) / 2 =
        oppositeIndex (edgeCount z o) (Nat.count (fun i => u i = true) k) := by
      rw [e]
      show stackHeight (edgeStack (N.names s) o.reverse c hcb hca)
        (oppositeIndex (edgeCount x o) k) / 2 = _
      rw [stackHeight_congr (v := reverseStack u (edgeCount x o)) fun i hi =>
        edgeStack_reverse _ o c hca hcb (lt_of_le_of_lt hi hop.1)]
      have hrev := stackHeight_reverseStack (u := u) hop.1
      rw [show edgeCount x o - 1 - oppositeIndex (edgeCount x o) k = k by
        unfold oppositeIndex; omega, htot] at hrev
      have hs : stackHeight u k = 2 * Nat.count (fun i => u i = true) k + 1 := by
        rw [stackHeight, Nat.count_succ, if_pos huk]
        omega
      unfold oppositeIndex at hrev ⊢
      omega
    have he : (flagAt x o c hca hcb k hk).edge = o.reverse ∧
        (flagAt x o c hca hcb k hk).face = c := by
      rw [e]
      exact ⟨rfl, rfl⟩
    rw [dif_pos (by rw [hh, he.1, edgeCount_reverse]; exact (oppositeIndex_lt hlt).1)]
    exact congrArg P ((flagAt_congr he.1 he.2 hh).trans
      (flagAt_reverse (x := z) o c hca hcb _ hlt))

/-- A named flag has its sheet of the summand. -/
theorem half_lt_of_name (hz : N.IsSummand z) {s : Fin 3} {φ : CellFlag x}
    (h : N.names s φ = true) : flagHeight (N.names s) φ / 2 < edgeCount z φ.edge := by
  have hu : edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index = true := by
    refine (dif_pos φ.index_lt_edgeCount).trans ?_
    rw [φ.flagAt_edge, h]
  have hle : Nat.count
      (fun i => edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true)
      (φ.index + 1) ≤ edgeCount z φ.edge :=
    (Nat.count_monotone _ φ.index_lt_edgeCount).trans_eq (hz.count_names s φ.edge φ.face
      φ.face_ne_corner φ.face_ne_far)
  rw [Nat.count_succ, if_pos hu] at hle
  rw [flagHeight, stackHeight, Nat.count_succ, if_pos hu]
  omega

/-- A named flag has an odd height. -/
theorem odd_of_name {m : CellFlag x → Bool} {φ : CellFlag x} (h : m φ = true) :
    Odd (flagHeight m φ) :=
  (odd_stackHeight_iff _ _).2
    ((dif_pos φ.index_lt_edgeCount).trans (by rw [φ.flagAt_edge, h]))

/-- Kept names are alike across a change that keeps the names and the kept flags. -/
theorem keptName_eq {P : CellFlag z → Bool} (hz : N.IsSummand z) {s : Fin 3} {φ φ' : CellFlag x}
    (hname : N.names s φ' = N.names s φ)
    (hflag : N.names s φ = true → ∀ h h',
      P (summandFlag φ' (flagHeight (N.names s) φ') h') =
        P (summandFlag φ (flagHeight (N.names s) φ) h)) :
    keptName P (N.names s) φ' = keptName P (N.names s) φ := by
  unfold keptName
  cases h : N.names s φ
  · simp [hname, h]
  · rw [hname, h, dif_pos (half_lt_of_name hz h), dif_pos (half_lt_of_name hz (hname.trans h)),
      hflag h]

/-- **The naming of a part of a summand** has no more crossings. -/
theorem exists_subNaming [Finite τ] (hz : N.IsSummand z)
    (hgz : ∀ f b, arcSum z f b = arcSum z (g.partner f) (g.vertexMap f b))
    (hc : IsCompatible z) (ho : ∀ t k, 7 ≤ k.val → z (t, k) ≤ 1)
    {R : Set (τ × Fin 10 × ℕ)} (hR : IsPieceSet g z R) :
    ∃ M : Naming g hx, M.IsSummand (piecePart z R) ∧ M.defect ≤ N.defect := by
  classical
  let P : CellFlag z → Bool := fun ψ => decide (ψ.pieceOf hc ∈ R)
  have hside : ∀ ψ, P ψ.sideFlip = P ψ := fun ψ =>
    decide_eq_decide.2 (sidePerm_mem_flagsIn hc ho ψ)
  have hend : ∀ ψ, P ψ.endFlip = P ψ := fun ψ => decide_eq_decide.2 (endPerm_mem_flagsIn hc ψ)
  have hsheet : ∀ ψ, P (g.sheetFlip hgz ψ) = P ψ := fun ψ =>
    decide_eq_decide.2 (sheetPerm_mem_flagsIn hc hgz hR ψ)
  have hcount : ∀ (s : Fin 3) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
      (hcb : c ≠ o.1.2.2) n, n ≤ edgeCount x o →
      Nat.count (fun i => edgeStack (keptName P (N.names s)) o c hca hcb i = true) n =
        Nat.count (fun i => keptPlace P o c hca hcb i = true)
          (Nat.count (fun i => edgeStack (N.names s) o c hca hcb i = true) n) := fun s o c hca hcb
      n hn => (count_congr fun i hi => edgeStack_keptName hz P s o c hca hcb (hi.trans_le hn)).trans
        (count_kept _ _ n)
  have hcorner : ∀ (s : Fin 3) t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
      Nat.count (fun i => cornerStack (N.names s) t hab hae hbe i = true) (arcSum x (t, a) b) =
        arcSum z (t, a) b →
      Nat.count (fun i => cornerStack (keptName P (N.names s)) t hab hae hbe i = true)
          (arcSum x (t, a) b) =
        Nat.count (fun i => keptPlace P ⟨(t, b, e), hbe⟩ a hab hae i = true)
          (arcSum z (t, a) b) := by
    intro s t a b e hab hae hbe h
    let o : OrientedEdge τ := ⟨(t, b, e), hbe⟩
    have hle : arcSum x (t, a) b ≤ edgeCount x o :=
      (Nat.le_add_right _ _).trans (edgeCount_eq x o hab hae).ge
    rw [count_congr fun i hi => (edgeStack_eq_cornerStack (keptName P (N.names s)) o a hab hae
      (i := i) hi).symm, hcount s o a hab hae _ hle, count_congr fun i hi =>
        edgeStack_eq_cornerStack (N.names s) o a hab hae (i := i) hi, h]
  have harc : ∀ t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
      Nat.count (fun i => cornerStack (N.names 1) t hab hae hbe i = true) (arcSum x (t, a) b) =
        arcSum z (t, a) b := fun t a b e hab hae hbe =>
    (N.balance_corner t a b e hab hae hbe).symm.trans (hz t a b e hab hae hbe)
  let M : Naming g hx :=
    { piece := keptName P (N.names 0)
      arc := keptName P (N.names 1)
      point := keptName P (N.names 2)
      piece_endFlip := fun φ => keptName_eq hz (N.piece_endFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_piece_endFlip φ).1
        refine (congrArg P ?_).trans (hend _)
        rw [← summandFlag_endFlip hz (φ := φ) (h := flagHeight (N.names 0) φ)
          ⟨min_le_left _ _, le_max_left _ _⟩ (odd_of_name h) hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      piece_sideFlip := fun φ => keptName_eq hz (N.piece_sideFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_piece_sideFlip φ).1
        refine (congrArg P ?_).trans (hside _)
        rw [← summandFlag_sideFlip hz (odd_of_name h) hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      arc_endFlip := fun φ => keptName_eq hz (N.arc_endFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_piece_endFlip φ).2
        refine (congrArg P ?_).trans (hend _)
        rw [← summandFlag_endFlip hz (φ := φ) (h := flagHeight (N.names 1) φ)
          ⟨min_le_right _ _, le_max_right _ _⟩ (odd_of_name h) hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      arc_sheetFlip := fun φ => keptName_eq hz (N.arc_sheetFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_arc_sheetFlip φ).1
        refine (congrArg P ?_).trans (hsheet _)
        rw [← summandFlag_sheetFlip hgz hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      point_sideFlip := fun φ => keptName_eq hz (N.point_sideFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_piece_sideFlip φ).2
        refine (congrArg P ?_).trans (hside _)
        rw [← summandFlag_sideFlip hz (odd_of_name h) hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      point_sheetFlip := fun φ => keptName_eq hz (N.point_sheetFlip φ) fun h hh hh' => by
        have e := (N.flagHeight_arc_sheetFlip φ).2
        refine (congrArg P ?_).trans (hsheet _)
        rw [← summandFlag_sheetFlip hgz hh (e ▸ hh')]
        exact flagAt_congr rfl rfl (congrArg (· / 2) e)
      balance_corner := fun t a b e hab hae hbe =>
        (hcorner 0 t a b e hab hae hbe (hz t a b e hab hae hbe)).trans
          (hcorner 1 t a b e hab hae hbe (harc t a b e hab hae hbe)).symm
      balance_edge := fun o c hca hcb => by
        rw [hcount 1 o c hca hcb _ le_rfl, hcount 2 o c hca hcb _ le_rfl, hz.count_names 1,
          hz.count_names 2] }
  have hnames : ∀ s, M.names s = keptName P (N.names s) := fun s => by fin_cases s <;> rfl
  refine ⟨M, fun t a b e hab hae hbe => ?_, ?_⟩
  · refine (hcorner 0 t a b e hab hae hbe (hz t a b e hab hae hbe)).trans ?_
    let o : OrientedEdge τ := ⟨(t, b, e), hbe⟩
    rw [count_congr (v := fun i => cornerStack P t hab hae hbe i) fun i hi => ?_]
    · let s : FlagPlace τ := ⟨(t, a, b, e), hab, hae, hbe⟩
      refine (card_flagPlace_eq P s).symm.trans (Eq.trans ?_
        ((card_flagPlace_eq (fun _ : CellFlag (piecePart z R) => true) s).trans
          (Nat.count_iff_forall.2 fun i hi => cornerStack_eq _ hab hae hbe hi)))
      refine Nat.card_congr (Equiv.trans
        { toFun := fun φ => ⟨⟨φ.1, of_decide_eq_true φ.2.2⟩, φ.2.1⟩
          invFun := fun φ => ⟨φ.1.1, φ.2, decide_eq_true φ.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        ((IsPieceSet.flagEquiv hc R).subtypeEquiv (p := fun φ => flagPlace φ.1 = s)
          (q := fun ψ => flagPlace ψ = s ∧ (fun _ => true) ψ = true) fun φ => ?_))
      rw [IsPieceSet.flagEquiv_apply]
      obtain ⟨h₁, h₂⟩ := partFlag_spec hc φ.1 φ.2
      have hplace : flagPlace (partFlag hc φ.1 φ.2) = flagPlace φ.1 := Subtype.ext (Prod.ext
        ((((partFlag hc φ.1 φ.2).pieceOf_spec (hc.mono piecePart_le)).1.symm.trans
          (congrArg Prod.fst h₁)).trans (φ.1.pieceOf_spec hc).1) h₂)
      rw [hplace]
      exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
    · have hi' : i < edgeCount z o :=
        hi.trans_le ((Nat.le_add_right _ _).trans (edgeCount_eq z o hab hae).ge)
      show keptPlace P o a hab hae i = cornerStack P t hab hae hbe i
      rw [keptPlace, dif_pos hi', flagAt_of_lt o a hab hae i hi' hi,
        cornerStack_eq P hab hae hbe hi]
  · unfold Naming.defect
    refine finsum_le_finsum' (Set.toFinite _) (Set.toFinite _) fun C => ?_
    have key : ∀ s s' : Fin 3, stackDefect (M.columnNames C s) (M.columnNames C s')
        (edgeCount x C.edge) ≤ stackDefect (N.columnNames C s) (N.columnNames C s')
          (edgeCount x C.edge) := fun s s' => by
      unfold Naming.columnNames
      rw [hnames, hnames]
      exact stackDefect_kept_le (keptPlace P C.edge C.face C.face_ne_fst C.face_ne_snd)
        (fun i hi => edgeStack_keptName hz P s _ _ _ _ hi)
        fun i hi => edgeStack_keptName hz P s' _ _ _ _ hi
    exact add_le_add (add_le_add (key 0 1) (key 0 2)) (key 1 2)

end LowDimensionalTopology.Tower
