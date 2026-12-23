/-
Exchanging the names on a set of patches.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Exchanges of names

Give every region of a chosen set of patches the other name.  If at every crossing the two twin
traces have equally many chosen sides, the new names are again a naming: between two names the
difference of the new counts at a gap is the sum, over the thresholds between the old counts, of
one less the number of chosen sides there.  So no crossing is added, and crossings with one chosen
side disappear.

## Main definitions

* `NormalSurfaces.Haken.chosenSides`: the chosen sides of a trace.
* `NormalSurfaces.Haken.Naming.IsExchangeSet`: sets of patches that can be exchanged.
* `NormalSurfaces.Haken.Naming.exchange`: the new naming.
* `NormalSurfaces.Haken.Naming.defect`: the number of crossings of a naming.

## Main results

* `NormalSurfaces.Haken.jumpSum_count_eq`: the new counts in one stack.
* `NormalSurfaces.Haken.Naming.columnDefect_exchange_le`: no column gets more crossings.
* `NormalSurfaces.Haken.Naming.defect_exchange_lt`: fewer crossings after an exchange.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

section Stack

variable (F : ℕ → ℕ → Bool)

/-- One less the number of chosen sides of the trace at the threshold `c` below the gap `g`. -/
def jump (g c : ℕ) : ℤ :=
  1 - (((F (g - 1) (2 * c)).toNat : ℤ) + (F (g - 1) (2 * c + 1)).toNat)

/-- The sum of the jumps below `v`. -/
def jumpSum (g v : ℕ) : ℤ := ∑ c ∈ Finset.range v, jump F g c

variable {F} {ι : Type*} {names names' : ι → ℕ → Bool} {n : ℕ}

/-- A jump is at most one in absolute value. -/
theorem abs_jump_le (g c : ℕ) : |jump F g c| ≤ 1 := by
  unfold jump
  cases F (g - 1) (2 * c) <;> cases F (g - 1) (2 * c + 1) <;> simp

/-- The new counts differ by the jumps between the old ones. -/
theorem jumpSum_count_eq
    (hnew : ∀ s k, k < n → names' s k = (names s k ^^ F k (stackHeight (names s) k)))
    (hF : ∀ s t k c, k + 1 < n → Crosses (names s) (names t) (k + 1) c →
      (F k (2 * c)).toNat + (F k (2 * c + 1)).toNat =
        (F (k + 1) (2 * c + 1)).toNat + (F (k + 1) (2 * c + 2)).toNat)
    {i : ℕ} (hi : i ≤ n) (s t : ι) :
    (Nat.count (fun j => names' s j = true) i : ℤ) -
        jumpSum F i (Nat.count (fun j => names s j = true) i) =
      Nat.count (fun j => names' t j = true) i -
        jumpSum F i (Nat.count (fun j => names t j = true) i) := by
  induction i with
  | zero => simp
  | succ k ih =>
    have ih' := ih (k.le_succ.trans hi)
    -- the change on the sheet `k` at the height `h`
    let Φ : ℕ → ℤ := fun h => jumpSum F k (h / 2) +
      ((decide (h % 2 = 1) ^^ F k h).toNat : ℤ) - jumpSum F (k + 1) ((h + 1) / 2)
    have hΦ : ∀ s, (Nat.count (fun j => names' s j = true) (k + 1) : ℤ) -
        jumpSum F (k + 1) (Nat.count (fun j => names s j = true) (k + 1)) =
        (Nat.count (fun j => names' s j = true) k : ℤ) -
          jumpSum F k (Nat.count (fun j => names s j = true) k) +
            Φ (stackHeight (names s) k) := fun s => by
      have hodd : decide (stackHeight (names s) k % 2 = 1) = names s k := by
        have h := odd_stackHeight_iff (names s) k
        rw [Nat.odd_iff] at h
        cases hb : names s k <;> simp [h, hb]
      have h₁ : stackHeight (names s) k / 2 = Nat.count (fun j => names s j = true) k ∧
          (stackHeight (names s) k + 1) / 2 = Nat.count (fun j => names s j = true) (k + 1) := by
        rw [stackHeight, Nat.count_succ]
        split <;> omega
      have hnew' : (Nat.count (fun j => names' s j = true) (k + 1) : ℤ) =
          Nat.count (fun j => names' s j = true) k +
            (names s k ^^ F k (stackHeight (names s) k)).toNat := by
        rw [Nat.count_succ, ← hnew s k hi]
        cases names' s k <;> simp
      simp only [Φ, hodd, h₁.1, h₁.2, hnew']
      ring
    have hconst : ∀ a b, stackHeight (names a) k ≤ stackHeight (names b) k →
        Φ (stackHeight (names a) k) = Φ (stackHeight (names b) k) := by
      intro a b hab
      have key : ∀ h, stackHeight (names a) k ≤ h → h ≤ stackHeight (names b) k →
          Φ (stackHeight (names a) k) = Φ h := by
        intro h h₁
        induction h, h₁ using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ h h₁ ihh =>
          intro h₂
          rw [ihh (Nat.le_of_succ_le h₂)]
          obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
          · simp only [Φ, show (2 * c + 1) / 2 = c by omega, show 2 * c / 2 = c by omega,
              show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) % 2 = 1 by omega,
              show 2 * c % 2 = 0 by omega, jumpSum, Finset.sum_range_succ, jump,
              Nat.add_sub_cancel]
            cases F k (2 * c) <;> cases F k (2 * c + 1) <;> simp
            ring
          · have hc : Crosses (names a) (names b) k c := crosses_iff_two_mul_succ_lt.2 (by omega)
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
              subst h0
              exact not_crosses_of_count_eq (by simp) c hc
            have he := hF a b j c hi hc
            simp only [Φ, show (2 * c + 1 + 1) / 2 = c + 1 by omega,
              show (2 * c + 1) / 2 = c by omega, show (2 * c + 1 + 1 + 1) / 2 = c + 1 by omega,
              show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1 + 1) % 2 = 0 by omega, jumpSum,
              Finset.sum_range_succ, jump, Nat.add_sub_cancel]
            rw [show 2 * c + 2 = 2 * c + 1 + 1 from rfl] at he
            revert he
            cases F j (2 * c) <;> cases F j (2 * c + 1) <;> cases F (j + 1) (2 * c + 1) <;>
              cases F (j + 1) (2 * c + 1 + 1) <;> simp
      exact key _ hab le_rfl
    rw [hΦ s, hΦ t, ih']
    rcases le_total (stackHeight (names s) k) (stackHeight (names t) k) with h | h
    · rw [hconst s t h]
    · rw [hconst t s h]

/-- Sums of numbers of absolute value at most one. -/
theorem abs_jumpSum_sub_le (g a b : ℕ) :
    |jumpSum F g a - jumpSum F g b| ≤ Nat.dist a b := by
  have key : ∀ {a b}, a ≤ b → |jumpSum F g b - jumpSum F g a| ≤ (b - a : ℕ) := by
    intro a b hab
    rw [jumpSum, jumpSum, ← Finset.sum_Ico_eq_sub _ hab]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => abs_jump_le g c).trans ?_
    simp
  rcases le_total a b with h | h
  · rw [abs_sub_comm, Nat.dist_eq_sub_of_le h]
    exact key h
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact key h

/-- A vanishing jump between two numbers. -/
theorem abs_jumpSum_sub_lt {g a b c : ℕ} (hc : ¬ (c < a ↔ c < b)) (h0 : jump F g c = 0) :
    |jumpSum F g a - jumpSum F g b| < Nat.dist a b := by
  have key : ∀ {a b}, a ≤ c → c < b → |jumpSum F g b - jumpSum F g a| < (b - a : ℕ) := by
    intro a b ha hb
    have e : jumpSum F g b - jumpSum F g a = (jumpSum F g b - jumpSum F g (c + 1)) +
        (jumpSum F g c - jumpSum F g a) := by
      rw [show jumpSum F g (c + 1) = jumpSum F g c + jump F g c from Finset.sum_range_succ _ _, h0]
      ring
    rw [e]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans
      (add_le_add (abs_jumpSum_sub_le g b (c + 1)) (abs_jumpSum_sub_le g c a))) ?_
    rw [Nat.dist_eq_sub_of_le_right (by omega : c + 1 ≤ b), Nat.dist_eq_sub_of_le_right ha]
    omega
  rcases le_total a b with h | h
  · rw [abs_sub_comm, Nat.dist_eq_sub_of_le h]
    exact key (by omega) (by omega)
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact key (by omega) (by omega)

/-- The distance of two numbers as an absolute value. -/
theorem dist_eq_abs (a b : ℕ) : (Nat.dist a b : ℤ) = |(a : ℤ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h, abs_of_nonneg (by omega)]
    omega

end Stack

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The number of chosen sides of a trace. -/
def chosenSides (f : CellFlag x × ℕ → Bool) (p : CellFlag x × ℕ) : ℕ :=
  (f p).toNat + (f (p.1, p.2 + 1)).toNat

/-- A gluing of finitely many tetrahedra has finitely many columns. -/
instance [Finite τ] : Finite (Column τ) :=
  Finite.of_injective (fun C : Column τ => (C.edge, C.face)) fun _ _ h =>
    Column.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- A set of patches with equally many chosen sides at twin traces. -/
structure IsExchangeSet (f : CellFlag x × ℕ → Bool) : Prop where
  /-- A patch is chosen as a whole. -/
  patch : ∀ p q, N.patchSetoid p q → f p = f q
  /-- Twin traces have equally many chosen sides. -/
  twin : ∀ φ v, N.IsTrace φ v → chosenSides f (φ, v) = chosenSides f (N.twin (φ, v))

/-- The name `s` after the exchange. -/
def flippedName (f : CellFlag x × ℕ → Bool) (s : Fin 3) (φ : CellFlag x) : Bool :=
  N.names s φ ^^ f (φ, flagHeight (N.names s) φ)

/-- The chosen regions in a column. -/
def columnChoice (f : CellFlag x × ℕ → Bool) (C : Column τ) (k h : ℕ) : Bool :=
  if hk : k < edgeCount x C.edge then f (N.columnRegion C k hk h) else false

/-- The new names in a column. -/
def flippedColumn (f : CellFlag x × ℕ → Bool) (C : Column τ) (s : Fin 3) : ℕ → Bool :=
  edgeStack (N.flippedName f s) C.edge C.face C.face_ne_fst C.face_ne_snd

variable {N} {f : CellFlag x × ℕ → Bool} (hf : N.IsExchangeSet f)

/-- The new names of a column flip the old ones at the chosen heights. -/
theorem flippedColumn_eq {C : Column τ} (s : Fin 3) {k : ℕ} (hk : k < edgeCount x C.edge) :
    N.flippedColumn f C s k = (N.columnNames C s k ^^
      N.columnChoice f C k (stackHeight (N.columnNames C s) k)) := by
  unfold flippedColumn columnNames edgeStack
  rw [dif_pos hk, dif_pos hk, flippedName, columnChoice, dif_pos hk,
    (N.flagHeight_flagAt C s hk).1]
  rfl

section

include hf

/-- In a column the two traces of a crossing have equally many chosen sides. -/
theorem IsExchangeSet.column (C : Column τ) (s t : Fin 3) {k c : ℕ}
    (hk : k + 1 < edgeCount x C.edge)
    (hc : Crosses (N.columnNames C s) (N.columnNames C t) (k + 1) c) :
    (N.columnChoice f C k (2 * c)).toNat + (N.columnChoice f C k (2 * c + 1)).toNat =
      (N.columnChoice f C (k + 1) (2 * c + 1)).toNat +
        (N.columnChoice f C (k + 1) (2 * c + 2)).toNat := by
  have hk₀ : k < edgeCount x C.edge := Nat.lt_of_succ_lt hk
  have hcT := (N.lt_edgeCount_of_crosses hk.le hc).2
  have hsides : ∀ (k v : ℕ) (hk : k < edgeCount x C.edge), v < 2 * N.columnTotal C →
      chosenSides f (N.columnTrace C k hk v) =
        (N.columnChoice f C k v).toNat + (N.columnChoice f C k (v + 1)).toNat := by
    intro k v hk hv
    unfold chosenSides columnChoice columnTrace columnRegion
    rw [dif_pos hk, dif_pos hk]
    by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
    · simp only [if_pos hα]
    · simp only [if_neg hα]
      rw [show 2 * N.columnTotal C - (v + 1) + 1 = 2 * N.columnTotal C - v by omega, add_comm]
  have h := hf.twin _ _ (N.isTrace_columnTrace hk₀ (crosses_iff_two_mul_lt.1 hc))
  rw [N.twin_columnTrace hk₀ hk hc] at h
  rw [← hsides k _ hk₀ (by omega), ← hsides (k + 1) _ hk (by omega)]
  exact h

/-- In a column the new counts differ by the jumps between the old ones. -/
theorem IsExchangeSet.count_eq (C : Column τ) (s t : Fin 3) {i : ℕ}
    (hi : i ≤ edgeCount x C.edge) :
    (Nat.count (fun j => N.flippedColumn f C s j = true) i : ℤ) -
        jumpSum (N.columnChoice f C) i (Nat.count (fun j => N.columnNames C s j = true) i) =
      Nat.count (fun j => N.flippedColumn f C t j = true) i -
        jumpSum (N.columnChoice f C) i (Nat.count (fun j => N.columnNames C t j = true) i) :=
  jumpSum_count_eq (names := N.columnNames C) (names' := N.flippedColumn f C)
    (F := N.columnChoice f C) (fun s _ hk => flippedColumn_eq s hk)
    (fun s t _ _ hk hc => hf.column C s t hk hc) hi s t

/-- Equal old counts give equal new counts. -/
theorem IsExchangeSet.count_flippedColumn (C : Column τ) (s t : Fin 3) {i : ℕ}
    (hi : i ≤ edgeCount x C.edge)
    (h : Nat.count (fun j => N.columnNames C s j = true) i =
      Nat.count (fun j => N.columnNames C t j = true) i) :
    Nat.count (fun j => N.flippedColumn f C s j = true) i =
      Nat.count (fun j => N.flippedColumn f C t j = true) i := by
  have e := hf.count_eq C s t hi
  rw [h] at e
  omega

/-- New names of pieces and arcs are kept by the change of the end. -/
theorem flippedName_endFlip {s : Fin 3} (hs : s = 0 ∨ s = 1) (φ : CellFlag x) :
    N.flippedName f s φ.endFlip = N.flippedName f s φ := by
  have hh := N.flagHeight_piece_endFlip φ
  have hstep : ∀ v, Surrounds φ N.piece N.arc v → f (φ.endFlip, v) = f (φ, v) := fun v hv =>
    (hf.patch _ _ (Relation.EqvGen.rel (φ, v) _ (Or.inl ⟨hv, rfl⟩))).symm
  rcases hs with rfl | rfl
  · show (N.piece φ.endFlip ^^ f (φ.endFlip, flagHeight N.piece φ.endFlip)) =
      (N.piece φ ^^ f (φ, flagHeight N.piece φ))
    rw [N.piece_endFlip, hh.1, hstep _ ⟨min_le_left _ _, le_max_left _ _⟩]
  · show (N.arc φ.endFlip ^^ f (φ.endFlip, flagHeight N.arc φ.endFlip)) =
      (N.arc φ ^^ f (φ, flagHeight N.arc φ))
    rw [N.arc_endFlip, hh.2, hstep _ ⟨min_le_right _ _, le_max_right _ _⟩]

/-- New names of pieces and points are kept by the change of the face. -/
theorem flippedName_sideFlip {s : Fin 3} (hs : s = 0 ∨ s = 2) (φ : CellFlag x) :
    N.flippedName f s φ.sideFlip = N.flippedName f s φ := by
  have hh := N.flagHeight_piece_sideFlip φ
  have hstep : ∀ v, Surrounds φ N.piece N.point v →
      f (φ.sideFlip, sideHeight φ (N.total φ) v) = f (φ, v) := fun v hv =>
    (hf.patch _ _ (Relation.EqvGen.rel (φ, v) _ (Or.inr (Or.inl ⟨hv, rfl⟩)))).symm
  rcases hs with rfl | rfl
  · show (N.piece φ.sideFlip ^^ f (φ.sideFlip, flagHeight N.piece φ.sideFlip)) =
      (N.piece φ ^^ f (φ, flagHeight N.piece φ))
    rw [N.piece_sideFlip, hh.1, hstep _ ⟨min_le_left _ _, le_max_left _ _⟩]
  · show (N.point φ.sideFlip ^^ f (φ.sideFlip, flagHeight N.point φ.sideFlip)) =
      (N.point φ ^^ f (φ, flagHeight N.point φ))
    rw [N.point_sideFlip, hh.2, hstep _ ⟨min_le_right _ _, le_max_right _ _⟩]

/-- New names of arcs and points are kept by the change of the tetrahedron. -/
theorem flippedName_sheetFlip {s : Fin 3} (hs : s = 1 ∨ s = 2) (φ : CellFlag x) :
    N.flippedName f s (g.sheetFlip hx φ) = N.flippedName f s φ := by
  have hh := N.flagHeight_arc_sheetFlip φ
  have hstep : ∀ v, Surrounds φ N.arc N.point v → f (g.sheetFlip hx φ, v) = f (φ, v) :=
    fun v hv => (hf.patch _ _ (Relation.EqvGen.rel (φ, v) _ (Or.inr (Or.inr ⟨hv, rfl⟩)))).symm
  rcases hs with rfl | rfl
  · show (N.arc (g.sheetFlip hx φ) ^^ f (g.sheetFlip hx φ, flagHeight N.arc (g.sheetFlip hx φ))) =
      (N.arc φ ^^ f (φ, flagHeight N.arc φ))
    rw [N.arc_sheetFlip, hh.1, hstep _ ⟨min_le_left _ _, le_max_left _ _⟩]
  · show (N.point (g.sheetFlip hx φ) ^^
        f (g.sheetFlip hx φ, flagHeight N.point (g.sheetFlip hx φ))) =
      (N.point φ ^^ f (φ, flagHeight N.point φ))
    rw [N.point_sheetFlip, hh.2, hstep _ ⟨min_le_right _ _, le_max_right _ _⟩]

end

variable (N) in
/-- **The naming after an exchange.** -/
def exchange (f : CellFlag x × ℕ → Bool) (hf : N.IsExchangeSet f) : Naming g hx where
  piece := N.flippedName f 0
  arc := N.flippedName f 1
  point := N.flippedName f 2
  piece_endFlip := flippedName_endFlip hf (Or.inl rfl)
  piece_sideFlip := flippedName_sideFlip hf (Or.inl rfl)
  arc_endFlip := flippedName_endFlip hf (Or.inr rfl)
  arc_sheetFlip := flippedName_sheetFlip hf (Or.inl rfl)
  point_sideFlip := flippedName_sideFlip hf (Or.inr rfl)
  point_sheetFlip := flippedName_sheetFlip hf (Or.inr rfl)
  balance_corner t a b e hab hae hbe := by
    let C : Column τ := ⟨⟨(t, b, e), hbe⟩, a, hab, hae⟩
    have hle : arcSum x (t, a) b ≤ edgeCount x C.edge := by
      rw [edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd]
      exact Nat.le_add_right _ _
    have hcor : ∀ m : CellFlag x → Bool,
        Nat.count (fun i => edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd i = true)
            (arcSum x (t, a) b) =
          Nat.count (fun i => cornerStack m t hab hae hbe i = true) (arcSum x (t, a) b) := fun m =>
      count_congr fun i hi => edgeStack_eq_cornerStack m C.edge C.face C.face_ne_fst
        C.face_ne_snd hi
    rw [← hcor, ← hcor]
    exact hf.count_flippedColumn C 0 1 hle
      ((hcor N.piece).trans ((N.balance_corner t a b e hab hae hbe).trans (hcor N.arc).symm))
  balance_edge o c hca hcb :=
    hf.count_flippedColumn ⟨o, c, hca, hcb⟩ 1 2 le_rfl
      ((N.count_columnNames ⟨o, c, hca, hcb⟩ 1).trans
        (N.count_columnNames ⟨o, c, hca, hcb⟩ 2).symm)

/-- The names of a column after the exchange. -/
theorem columnNames_exchange (C : Column τ) (s : Fin 3) :
    (N.exchange f hf).columnNames C s = N.flippedColumn f C s := by
  fin_cases s <;> rfl

variable (N) in
/-- The crossings of a column. -/
def columnDefect (C : Column τ) : ℕ :=
  stackDefect (N.columnNames C 0) (N.columnNames C 1) (edgeCount x C.edge) +
    stackDefect (N.columnNames C 0) (N.columnNames C 2) (edgeCount x C.edge) +
      stackDefect (N.columnNames C 1) (N.columnNames C 2) (edgeCount x C.edge)

variable (N) in
/-- The number of crossings of a naming. -/
noncomputable def defect : ℕ := ∑ᶠ C : Column τ, N.columnDefect C

/-- An exchange brings two counts no further apart. -/
theorem dist_exchange_le (C : Column τ) (s t : Fin 3) {i : ℕ} (hi : i ≤ edgeCount x C.edge) :
    Nat.dist (Nat.count (fun j => (N.exchange f hf).columnNames C s j = true) i)
        (Nat.count (fun j => (N.exchange f hf).columnNames C t j = true) i) ≤
      Nat.dist (Nat.count (fun j => N.columnNames C s j = true) i)
        (Nat.count (fun j => N.columnNames C t j = true) i) := by
  simp only [columnNames_exchange hf]
  rw [← Int.ofNat_le, dist_eq_abs]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_jumpSum_sub_le (F := N.columnChoice f C) i
    (Nat.count (fun j => N.columnNames C s j = true) i)
    (Nat.count (fun j => N.columnNames C t j = true) i))
  linarith [hf.count_eq C s t hi]

/-- An exchange adds no crossing in a column. -/
theorem columnDefect_exchange_le (C : Column τ) :
    (N.exchange f hf).columnDefect C ≤ N.columnDefect C := by
  have h : ∀ s t : Fin 3, stackDefect ((N.exchange f hf).columnNames C s)
      ((N.exchange f hf).columnNames C t) (edgeCount x C.edge) ≤
      stackDefect (N.columnNames C s) (N.columnNames C t) (edgeCount x C.edge) := fun s t =>
    Finset.sum_le_sum fun i hi =>
      dist_exchange_le hf C s t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  exact Nat.add_le_add (Nat.add_le_add (h 0 1) (h 0 2)) (h 1 2)

/-- **An exchange removes the crossings with one chosen side.** -/
theorem defect_exchange_lt [Finite τ] {φ : CellFlag x} {v : ℕ} (hv : N.IsTrace φ v)
    (h1 : chosenSides f (φ, v) = 1) : (N.exchange f hf).defect < N.defect := by
  obtain ⟨ψ, c, hψ, hψ1⟩ : ∃ ψ c, N.IsTrace ψ (2 * c) ∧ chosenSides f (ψ, 2 * c) = 1 := by
    obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
    · exact ⟨φ, c, hv, h1⟩
    · refine ⟨lowerFlag φ, c, N.isTrace_lowerFlag hv, ?_⟩
      rw [← N.twin_odd, ← hf.twin _ _ hv, h1]
  obtain ⟨a, b, hab⟩ := (N.isTrace_iff ψ _).1 hψ
  have hh : ∀ s, flagHeight (N.names s) ψ =
      stackHeight (N.columnNames (flagColumn ψ) s) ψ.index := fun s => rfl
  rw [hh, hh] at hab
  have hc := crosses_iff_two_mul_lt.2 hab
  have hk : ψ.index < edgeCount x (flagColumn ψ).edge := ψ.index_lt_edgeCount
  have hjump : jump (N.columnChoice f (flagColumn ψ)) (ψ.index + 1) c = 0 := by
    have e : ∀ w, N.columnChoice f (flagColumn ψ) ψ.index w = f (ψ, w) := fun w => by
      rw [columnChoice, dif_pos hk, N.columnRegion_flagColumn]
    rw [jump, Nat.add_sub_cancel, e, e]
    unfold chosenSides at hψ1
    dsimp only at hψ1
    omega
  have hlt : ∀ s t : Fin 3,
      Crosses (N.columnNames (flagColumn ψ) s) (N.columnNames (flagColumn ψ) t) (ψ.index + 1) c →
      stackDefect ((N.exchange f hf).columnNames (flagColumn ψ) s)
          ((N.exchange f hf).columnNames (flagColumn ψ) t) (edgeCount x (flagColumn ψ).edge) <
        stackDefect (N.columnNames (flagColumn ψ) s) (N.columnNames (flagColumn ψ) t)
          (edgeCount x (flagColumn ψ).edge) := fun s t hst => by
    refine Finset.sum_lt_sum (fun i hi => dist_exchange_le hf _ s t
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) ⟨ψ.index + 1, Finset.mem_range.2 (by omega), ?_⟩
    simp only [columnNames_exchange hf]
    rw [← Int.ofNat_lt, dist_eq_abs]
    refine lt_of_le_of_lt (le_of_eq (congrArg abs ?_)) (abs_jumpSum_sub_lt
      (F := N.columnChoice f (flagColumn ψ)) (g := ψ.index + 1) hst hjump)
    linarith [hf.count_eq (flagColumn ψ) s t hk]
  have hle : ∀ s t : Fin 3, stackDefect ((N.exchange f hf).columnNames (flagColumn ψ) s)
      ((N.exchange f hf).columnNames (flagColumn ψ) t) (edgeCount x (flagColumn ψ).edge) ≤
      stackDefect (N.columnNames (flagColumn ψ) s) (N.columnNames (flagColumn ψ) t)
        (edgeCount x (flagColumn ψ).edge) := fun s t =>
    Finset.sum_le_sum fun i hi =>
      dist_exchange_le hf _ s t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have := Fintype.ofFinite (Column τ)
  simp only [defect, finsum_eq_sum_of_fintype]
  refine Finset.sum_lt_sum (fun C _ => columnDefect_exchange_le hf C)
    ⟨flagColumn ψ, Finset.mem_univ _, ?_⟩
  have hcases : Crosses (N.columnNames (flagColumn ψ) 0) (N.columnNames (flagColumn ψ) 1)
      (ψ.index + 1) c ∨ Crosses (N.columnNames (flagColumn ψ) 0) (N.columnNames (flagColumn ψ) 2)
      (ψ.index + 1) c := by
    by_contra hno
    obtain ⟨h01, h02⟩ := not_or.1 hno
    simp only [Crosses, not_not] at h01 h02
    have hall : ∀ s, (c < Nat.count (fun j => N.columnNames (flagColumn ψ) 0 j = true)
        (ψ.index + 1) ↔ c < Nat.count (fun j => N.columnNames (flagColumn ψ) s j = true)
        (ψ.index + 1)) := fun s => by
      fin_cases s
      exacts [Iff.rfl, h01, h02]
    exact hc ((hall a).symm.trans (hall b))
  have l01 := hle 0 1
  have l02 := hle 0 2
  have l12 := hle 1 2
  unfold columnDefect
  rcases hcases with h | h
  · have := hlt 0 1 h
    omega
  · have := hlt 0 2 h
    omega

end Naming

end NormalSurfaces.Haken
