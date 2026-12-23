import Canon.Other.Proofs.LinkHomology.Spectrum.HomotopyColimit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
# Normal forms in homotopy colimits over posets

Every point of a homotopy colimit over a poset is the base point or comes from exactly one cell
point whose times are strictly between zero and one and whose point is not the base point. For a
finite poset and compact Hausdorff spaces the homotopy colimit is therefore compact Hausdorff.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.LinkHomology

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P] (D : HomotopyCoherentDiagram P)

/-- The objects of a chain before the last, between the top and the last. -/
theorem isChainBetween_init {x : P} {m : ℕ} {c : Fin (m + 1) → P} (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) :
    IsChainBetween x (c ∘ Fin.castSucc) (c (Fin.last m)) :=
  ⟨h₁ _, fun _ => h₁ _, fun i => h₂ _ _ i.castSucc_lt_last, fun _ _ h => h₂ _ _ h⟩

/-- The data of a reduced cell point: its top, its objects with their times, and its point. -/
abbrev NormalPoint : Type := Σ a : P, List (P × I) × D.space a

open scoped Classical in
/-- A cell point pushed along its last time zero and rid of its times one. -/
def normalPoint : ∀ (x : P) (m : ℕ) (c : Fin m → P), (∀ i, c i < x) →
    (∀ i j, i < j → c j < c i) → (Fin m → I) → D.space x → D.NormalPoint
  | x, 0, _, _, _, _, p => ⟨x, [], p⟩
  | x, m + 1, c, h₁, h₂, t, p =>
    if t (Fin.last m) = 0 then
      ⟨c (Fin.last m), [], D.map (isChainBetween_init h₁ h₂) (t ∘ Fin.castSucc, p)⟩
    else
      let r := normalPoint x m (c ∘ Fin.castSucc) (fun _ => h₁ _) (fun _ _ h => h₂ _ _ h)
        (t ∘ Fin.castSucc) p
      if t (Fin.last m) = 1 then r else ⟨r.1, r.2.1 ++ [(c (Fin.last m), t (Fin.last m))], r.2.2⟩

theorem normalPoint_congr {x : P} {m m' : ℕ} (e : m' = m) {c : Fin m → P} {c' : Fin m' → P}
    (h₁ : ∀ i, c i < x) (h₂ : ∀ i j, i < j → c j < c i) (h₁' : ∀ i, c' i < x)
    (h₂' : ∀ i j, i < j → c' j < c' i) {t : Fin m → I} {t' : Fin m' → I}
    (hc : ∀ i, c' i = c (i.cast e)) (ht : ∀ i, t' i = t (i.cast e)) (p : D.space x) :
    D.normalPoint x m' c' h₁' h₂' t' p = D.normalPoint x m c h₁ h₂ t p := by
  subst e
  obtain rfl : c' = c := funext hc
  obtain rfl : t' = t := funext ht
  rfl

theorem map_chain_congr {x y y' : P} (ey : y' = y) {m m' : ℕ} (e : m' = m) {c : Fin m → P}
    {c' : Fin m' → P}
    (hc : IsChainBetween x c y) (hc' : IsChainBetween x c' y') {t : Fin m → I} {t' : Fin m' → I}
    (h : ∀ i, c' i = c (i.cast e)) (ht : ∀ i, t' i = t (i.cast e)) (p : D.space x) :
    (⟨y', [], D.map hc' (t', p)⟩ : D.NormalPoint) = ⟨y, [], D.map hc (t, p)⟩ := by
  subst e ey
  obtain rfl : c' = c := funext h
  obtain rfl : t' = t := funext ht
  rfl

theorem normalPoint_last_zero {x : P} {m : ℕ} {c : Fin (m + 1) → P} (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) {t : Fin (m + 1) → I} (h : t (Fin.last m) = 0)
    (p : D.space x) : D.normalPoint x (m + 1) c h₁ h₂ t p =
      ⟨c (Fin.last m), [], D.map (isChainBetween_init h₁ h₂) (t ∘ Fin.castSucc, p)⟩ :=
  if_pos h

theorem normalPoint_last_one {x : P} {m : ℕ} {c : Fin (m + 1) → P} (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) {t : Fin (m + 1) → I} (h : t (Fin.last m) = 1)
    (p : D.space x) : D.normalPoint x (m + 1) c h₁ h₂ t p =
      D.normalPoint x m (c ∘ Fin.castSucc) (fun _ => h₁ _) (fun _ _ h => h₂ _ _ h)
        (t ∘ Fin.castSucc) p :=
  (if_neg (by rw [h]; exact one_ne_zero)).trans (if_pos h)

theorem normalPoint_last_interior {x : P} {m : ℕ} {c : Fin (m + 1) → P} (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) {t : Fin (m + 1) → I} (h0 : t (Fin.last m) ≠ 0)
    (h1 : t (Fin.last m) ≠ 1) (p : D.space x) : D.normalPoint x (m + 1) c h₁ h₂ t p =
      let r := D.normalPoint x m (c ∘ Fin.castSucc) (fun _ => h₁ _) (fun _ _ h => h₂ _ _ h)
        (t ∘ Fin.castSucc) p
      ⟨r.1, r.2.1 ++ [(c (Fin.last m), t (Fin.last m))], r.2.2⟩ :=
  (if_neg h0).trans (if_neg h1)

theorem normalPoint_base : ∀ (x : P) (m : ℕ) (c : Fin m → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (t : Fin m → I),
    (D.normalPoint x m c h₁ h₂ t (D.base x)).2.2 = D.base _
  | _, 0, _, _, _, _ => rfl
  | x, m + 1, c, h₁, h₂, t => by
    by_cases h0 : t (Fin.last m) = 0
    · rw [D.normalPoint_last_zero h₁ h₂ h0]
      exact D.map_base _ _
    by_cases h1 : t (Fin.last m) = 1
    · rw [D.normalPoint_last_one h₁ h₂ h1]
      exact normalPoint_base x m _ _ _ _
    · rw [D.normalPoint_last_interior h₁ h₂ h0 h1]
      exact normalPoint_base x m _ _ _ _

theorem normalPoint_of_interior : ∀ (x : P) (m : ℕ) (c : Fin m → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (t : Fin m → I), (∀ i, t i ≠ 0 ∧ t i ≠ 1) →
    ∀ p, D.normalPoint x m c h₁ h₂ t p = ⟨x, List.ofFn fun i => (c i, t i), p⟩
  | _, 0, _, _, _, _, _, _ => rfl
  | x, m + 1, c, h₁, h₂, t, ht, p => by
    rw [D.normalPoint_last_interior h₁ h₂ (ht _).1 (ht _).2]
    dsimp only
    rw [normalPoint_of_interior x m _ _ _ (t ∘ Fin.castSucc) (fun i => ht _) p]
    rw [List.ofFn_succ' fun i => (c i, t i), List.concat_eq_append]
    rfl

theorem normalPoint_one : ∀ (x : P) (m : ℕ) (c : Fin (m + 1) → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) (t : Fin (m + 1) → I), t i = 1 → ∀ p,
    D.normalPoint x (m + 1) c h₁ h₂ t p = D.normalPoint x m (c ∘ i.succAbove) (fun _ => h₁ _)
      (fun _ _ h => h₂ _ _ (Fin.strictMono_succAbove i h)) (t ∘ i.succAbove) p := by
  intro x m
  induction m with
  | zero =>
    intro c h₁ h₂ i t hi p
    obtain rfl : i = Fin.last 0 := Fin.ext (by simp)
    rw [D.normalPoint_last_one h₁ h₂ hi]
    exact D.normalPoint_congr rfl _ _ _ _ (fun j => j.elim0) (fun j => j.elim0) p
  | succ m ih =>
    intro c h₁ h₂ i t hi p
    cases i using Fin.lastCases with
    | last =>
      rw [D.normalPoint_last_one h₁ h₂ hi]
      exact D.normalPoint_congr rfl _ _ _ _ (fun j => by simp [Fin.succAbove_last])
        (fun j => by simp [Fin.succAbove_last]) p
    | cast i =>
      have hlast : i.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) :=
        Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)
      have hinit : ∀ j : Fin m, i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc :=
        fun j => Fin.castSucc_succAbove_castSucc
      have e := D.normalPoint_congr (x := x) rfl (fun j => h₁ ((i.succAbove j).castSucc))
        (fun a b h => h₂ _ _ (Fin.strictMono_succAbove i h))
        (c' := (c ∘ i.castSucc.succAbove) ∘ Fin.castSucc) (fun j => h₁ _)
        (fun a b h => h₂ _ _ (Fin.strictMono_succAbove i.castSucc h))
        (t := fun j => t (i.succAbove j).castSucc)
        (t' := (t ∘ i.castSucc.succAbove) ∘ Fin.castSucc) (fun j => congrArg c (hinit j))
        (fun j => congrArg t (hinit j)) p
      have hstep := ih (c ∘ Fin.castSucc) (fun _ => h₁ _) (fun _ _ h => h₂ _ _ h) i
        (t ∘ Fin.castSucc) hi p
      have hl : (t ∘ i.castSucc.succAbove) (Fin.last m) = t (Fin.last (m + 1)) :=
        congrArg t hlast
      by_cases h0 : t (Fin.last (m + 1)) = 0
      · rw [D.normalPoint_last_zero h₁ h₂ h0, D.normalPoint_last_zero _ _ (hl.trans h0)]
        rw [D.map_one (isChainBetween_init h₁ h₂) i (t ∘ Fin.castSucc) hi p]
        exact (D.map_chain_congr (congrArg c hlast) (m := m) (m' := m) rfl _ _
          (fun j => congrArg c (hinit j)) (fun j => congrArg t (hinit j)) p).symm
      by_cases h1 : t (Fin.last (m + 1)) = 1
      · rw [D.normalPoint_last_one h₁ h₂ h1, D.normalPoint_last_one _ _ (hl.trans h1), hstep]
        exact e.symm
      · rw [D.normalPoint_last_interior h₁ h₂ h0 h1,
          D.normalPoint_last_interior _ _ (fun h => h0 (hl.symm.trans h))
              (fun h => h1 (hl.symm.trans h)), hstep]
        simp only [Function.comp_apply, hlast]
        rw [e]
        rfl

theorem normalPoint_zero : ∀ (x : P) (m : ℕ) (c : Fin m → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin m) (a : ℕ) (e : a = m - (i + 1)) (t : Fin m → I),
    t i = 0 → ∀ p, D.normalPoint x m c h₁ h₂ t p =
      D.normalPoint (c i) a (fun j => c ⟨i + 1 + j, by omega⟩)
        (fun _ => h₂ _ _ (by simp only [Fin.lt_def]; omega))
        (fun _ _ h => h₂ _ _ (by simp only [Fin.lt_def] at h ⊢; omega))
        (fun j => t ⟨i + 1 + j, by omega⟩)
        (D.map (⟨h₁ i, fun _ => h₁ _, fun j => h₂ _ _ j.isLt, fun _ _ h => h₂ _ _ h⟩ :
          IsChainBetween x (c ∘ Fin.castLE i.isLt.le) (c i)) (t ∘ Fin.castLE i.isLt.le, p)) := by
  intro x m
  induction m with
  | zero => intro c h₁ h₂ i; exact i.elim0
  | succ m ih =>
    intro c h₁ h₂ i a e t hi p
    cases i using Fin.lastCases with
    | last =>
      obtain rfl : a = 0 := e.trans (by simp)
      rw [D.normalPoint_last_zero h₁ h₂ hi]
      rfl
    | cast i =>
      have hi' : (i.castSucc : ℕ) = (i : ℕ) := rfl
      have hlt := i.isLt
      obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨m - (i + 1), by omega⟩
      have ea : a = m - (i + 1) := by omega
      have hlast : (⟨(i.castSucc : ℕ) + 1 + (Fin.last a : ℕ), by simp; omega⟩ : Fin (m + 1)) =
          Fin.last m := Fin.ext (by simp; omega)
      have hstep := ih (c ∘ Fin.castSucc) (fun _ => h₁ _) (fun _ _ h => h₂ _ _ h) i a ea
        (t ∘ Fin.castSucc) hi p
      by_cases h0 : t (Fin.last m) = 0
      · rw [D.normalPoint_last_zero h₁ h₂ h0,
          D.normalPoint_last_zero _ _ ((congrArg t hlast).trans h0)]
        rw [D.map_zero (isChainBetween_init h₁ h₂) i (t ∘ Fin.castSucc) hi p]
        exact (D.map_chain_congr (congrArg c hlast) ea _ _
          (fun j => congrArg c (Fin.ext rfl)) (fun j => congrArg t (Fin.ext rfl)) _).symm
      by_cases h1 : t (Fin.last m) = 1
      · rw [D.normalPoint_last_one h₁ h₂ h1,
          D.normalPoint_last_one _ _ ((congrArg t hlast).trans h1), hstep]
        rfl
      · rw [D.normalPoint_last_interior h₁ h₂ h0 h1,
          D.normalPoint_last_interior _ _ (fun h => h0 ((congrArg t hlast).symm.trans h))
            (fun h => h1 ((congrArg t hlast).symm.trans h)),
          hstep]
        simp only [hlast]
        rfl

open scoped Classical in
/-- The normal form of a cell point, none for the base point. -/
def normalForm : D.Cells → Option D.NormalPoint
  | .inl ⟨C, t, p⟩ =>
    let r := D.normalPoint C.top C.length C.vertices C.lt_top C.anti t p
    if r.2.2 = D.base r.1 then none else some r
  | .inr _ => none

theorem normalForm_eq_of_rel {a b : D.Cells} (h : D.CellRel a b) :
    D.normalForm a = D.normalForm b := by
  rcases h with ⟨x, m, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩ | ⟨C, i, t, p, hi, rfl, rfl⟩ |
    ⟨C, t, rfl, rfl⟩
  · simp only [normalForm]
    rw [D.normalPoint_one x m c h₁ h₂ i t hi p]
    rfl
  · obtain ⟨x, m, c, h₁, h₂⟩ := C
    simp only [normalForm]
    rw [D.normalPoint_zero x m c h₁ h₂ i _ rfl t hi p]
    rfl
  · simp only [normalForm]
    rw [if_pos (D.normalPoint_base _ _ _ _ _ _)]

/-- A cell point with times strictly inside and a point other than the base point, or the extra
point. -/
def IsReduced : D.Cells → Prop
  | .inl ⟨C, t, p⟩ => (∀ i, t i ≠ 0 ∧ t i ≠ 1) ∧ p ≠ D.base C.top
  | .inr _ => True

theorem eq_of_normalForm_eq {a b : D.Cells} (ha : D.IsReduced a) (hb : D.IsReduced b)
    (h : D.normalForm a = D.normalForm b) : a = b := by
  have key : ∀ (C : ChainBelow P) t p, D.IsReduced (.inl ⟨C, t, p⟩) →
      D.normalForm (.inl ⟨C, t, p⟩) =
        some ⟨C.top, List.ofFn fun i => (C.vertices i, t i), p⟩ := by
    intro C t p hr
    simp only [normalForm]
    rw [D.normalPoint_of_interior _ _ _ _ _ t hr.1 p, if_neg hr.2]
  rcases a with ⟨⟨x, m, c, h₁, h₂⟩, t, p⟩ | u <;>
    rcases b with ⟨⟨x', m', c', h₁', h₂'⟩, t', p'⟩ | u'
  · rw [key _ t p ha, key _ t' p' hb, Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hx, h⟩ := h
    obtain rfl : x = x' := hx
    rw [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨hl, rfl⟩ := h
    obtain rfl : m = m' := by simpa using congrArg List.length hl
    rw [List.ofFn_inj, funext_iff] at hl
    obtain rfl : c = c' := funext fun i => congrArg Prod.fst (hl i)
    obtain rfl : t = t' := funext fun i => congrArg Prod.snd (hl i)
    rfl
  · rw [key _ t p ha] at h
    cases h
  · rw [key _ t' p' hb] at h
    cases h
  · rfl

/-- At most `N` identifications lead from one cell point to another. -/
def Reaches : ℕ → D.Cells → D.Cells → Prop
  | 0, a, b => a = b
  | N + 1, a, b => ∃ c, (a = c ∨ D.CellRel a c) ∧ Reaches N c b

variable {D}

theorem Reaches.mono {a b : D.Cells} {N : ℕ} :
    ∀ {M}, N ≤ M → D.Reaches N a b → D.Reaches M a b := by
  induction N generalizing a with
  | zero =>
    intro M
    induction M generalizing a with
    | zero => exact fun _ h => h
    | succ M ih => exact fun _ h => ⟨a, .inl rfl, ih (Nat.zero_le M) h⟩
  | succ N ih =>
    intro M hM h
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c, hc, ih (by omega) h⟩

theorem Reaches.mk_eq {a b : D.Cells} {N : ℕ} (h : D.Reaches N a b) :
    Quot.mk D.CellRel a = Quot.mk D.CellRel b := by
  induction N generalizing a with
  | zero => exact congrArg _ h
  | succ N ih =>
    obtain ⟨c, rfl | hc, h⟩ := h
    · exact ih h
    · exact (Quot.sound hc).trans (ih h)

variable (D)

theorem exists_reaches_isReduced_aux : ∀ (m : ℕ) (C : ChainBelow P), C.length = m →
    ∀ t p, ∃ b, D.Reaches (m + 1) (.inl ⟨C, t, p⟩) b ∧ D.IsReduced b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C hC t p
    obtain ⟨x, m', c, h₁, h₂⟩ := C
    obtain rfl : m' = m := hC
    by_cases h : ∀ i, t i ≠ 0 ∧ t i ≠ 1
    · by_cases hp : p = D.base x
      · subst hp
        exact ⟨.inr PUnit.unit, ⟨_, .inr (.inr (.inr ⟨⟨x, m', c, h₁, h₂⟩, t, rfl, rfl⟩)),
          Reaches.mono (Nat.zero_le _) rfl⟩, trivial⟩
      · exact ⟨_, Reaches.mono (Nat.zero_le _) rfl, h, hp⟩
    rw [not_forall] at h
    obtain ⟨i, hi⟩ := h
    rw [not_and_or, not_not, not_not] at hi
    have hlt : (i : ℕ) < m' := i.isLt
    rcases hi with hi | hi
    · obtain ⟨b, hb, hr⟩ := ih (m' - (i + 1)) (by omega)
        (ChainBelow.drop ⟨x, m', c, h₁, h₂⟩ i) rfl _ _
      exact ⟨b, ⟨_, .inr (.inr (.inl ⟨⟨x, m', c, h₁, h₂⟩, i, t, p, hi, rfl, rfl⟩)),
        hb.mono (by omega)⟩, hr⟩
    · obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
      obtain ⟨b, hb, hr⟩ := ih m (by omega) (ChainBelow.removeNth c h₁ h₂ i) rfl
        (t ∘ i.succAbove) p
      exact ⟨b, ⟨_, .inr (.inl ⟨x, m, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩), hb⟩, hr⟩

theorem length_le_card [Fintype P] (C : ChainBelow P) : C.length ≤ Fintype.card P := by
  have hinj : Function.Injective C.vertices := fun i j h => by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h (C.anti i j hij).ne'
    · exact hij
    · exact absurd h (C.anti j i hij).ne
  simpa using Fintype.card_le_of_injective _ hinj

/-- Every point is the class of a reduced cell point, reached in boundedly many steps. -/
theorem exists_reaches_isReduced [Fintype P] (a : D.Cells) :
    ∃ b, D.Reaches (Fintype.card P + 1) a b ∧ D.IsReduced b := by
  rcases a with ⟨C, t, p⟩ | u
  · obtain ⟨b, hb, hr⟩ := D.exists_reaches_isReduced_aux _ C rfl t p
    exact ⟨b, hb.mono (Nat.succ_le_succ (length_le_card C)), hr⟩
  · exact ⟨_, Reaches.mono (Nat.zero_le _) rfl, (trivial : D.IsReduced (.inr u))⟩

theorem normalForm_eq_of_mk_eq {a b : D.Cells}
    (h : Quot.mk D.CellRel a = Quot.mk D.CellRel b) : D.normalForm a = D.normalForm b :=
  congrArg (Quot.lift D.normalForm fun _ _ => D.normalForm_eq_of_rel) h

/-- Two reduced cell points with the same class are equal. -/
theorem eq_of_mk_eq {a b : D.Cells} (ha : D.IsReduced a) (hb : D.IsReduced b)
    (h : Quot.mk D.CellRel a = Quot.mk D.CellRel b) : a = b :=
  D.eq_of_normalForm_eq ha hb (D.normalForm_eq_of_mk_eq h)

theorem finite_chainBelow [Finite P] : Finite (ChainBelow P) := by
  have := Fintype.ofFinite P
  refine Finite.of_injective (β := Σ _ : P, Σ m : Fin (Fintype.card P + 1), Fin m → P)
    (fun C => ⟨C.top, ⟨C.length, Nat.lt_succ_of_le (length_le_card C)⟩, C.vertices⟩) ?_
  rintro ⟨x, m, c, h⟩ ⟨x', m', c', h'⟩ e
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  rw [heq_eq_eq, Sigma.mk.injEq] at e
  obtain rfl : m = m' := congrArg Fin.val e.1
  obtain rfl : c = c' := eq_of_heq e.2
  rfl

variable [Finite P] [∀ x, CompactSpace (D.space x)] [∀ x, T2Space (D.space x)]

omit [∀ x, T2Space (D.space x)] in
theorem compactSpace_cells : CompactSpace D.Cells :=
  have := finite_chainBelow (P := P)
  inferInstance

omit [∀ x, T2Space (D.space x)] in
theorem compactSpace_hocolim : CompactSpace D.Hocolim :=
  have := compactSpace_cells D
  inferInstanceAs (CompactSpace (Quot _))

theorem isClosed_cellRel : IsClosed {q : D.Cells × D.Cells | D.CellRel q.1 q.2} := by
  have := finite_chainBelow (P := P)
  let inl' : ∀ C : ChainBelow P, C(((Fin C.length → I) × D.space C.top), D.Cells) := fun C =>
    ⟨fun z => .inl ⟨C, z⟩, continuous_inl.comp continuous_sigmaMk⟩
  let one : (Σ C : ChainBelow P, Fin C.length) → Set (D.Cells × D.Cells) := fun z =>
    match z with
    | ⟨⟨_, 0, _⟩, i⟩ => i.elim0
    | ⟨⟨x, m + 1, c, h₁, h₂⟩, i⟩ =>
      (fun w : (Fin (m + 1) → I) × D.space x => (inl' ⟨x, m + 1, c, h₁, h₂⟩ w,
        inl' (ChainBelow.removeNth c h₁ h₂ i) (w.1 ∘ i.succAbove, w.2))) '' {w | w.1 i = 1}
  let zero : (Σ C : ChainBelow P, Fin C.length) → Set (D.Cells × D.Cells) := fun z =>
    (fun w : (Fin z.1.length → I) × D.space z.1.top => (inl' z.1 w,
      inl' (z.1.drop z.2) ((fun j : Fin (z.1.length - (z.2 + 1)) => w.1 ⟨z.2 + 1 + j, by omega⟩),
        D.map (z.1.isChainBetween_take z.2) (w.1 ∘ Fin.castLE z.2.isLt.le, w.2)))) ''
      {w | w.1 z.2 = 0}
  let base : ChainBelow P → Set (D.Cells × D.Cells) := fun C =>
    range fun t : Fin C.length → I => (inl' C (t, D.base C.top), Sum.inr PUnit.unit)
  have h : {q : D.Cells × D.Cells | D.CellRel q.1 q.2} =
      (⋃ z, one z) ∪ (⋃ z, zero z) ∪ ⋃ C, base C := by
    ext ⟨a, b⟩
    constructor
    · rintro (⟨x, m, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩ | ⟨C, i, t, p, hi, rfl, rfl⟩ |
        ⟨C, t, rfl, rfl⟩)
      · exact .inl (.inl (mem_iUnion.2 ⟨⟨⟨x, m + 1, c, h₁, h₂⟩, i⟩, (t, p), hi, rfl⟩))
      · exact .inl (.inr (mem_iUnion.2 ⟨⟨C, i⟩, (t, p), hi, rfl⟩))
      · exact .inr (mem_iUnion.2 ⟨C, t, rfl⟩)
    · rintro ((h | h) | h) <;> obtain ⟨z, hz⟩ := mem_iUnion.1 h
      · obtain ⟨⟨x, _ | m, c, h₁, h₂⟩, i⟩ := z
        · exact i.elim0
        obtain ⟨⟨t, p⟩, hi, e⟩ := hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact .inl ⟨x, m, c, h₁, h₂, i, t, p, hi, rfl, rfl⟩
      · obtain ⟨C, i⟩ := z
        obtain ⟨⟨t, p⟩, hi, e⟩ := hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact .inr (.inl ⟨C, i, t, p, hi, rfl, rfl⟩)
      · obtain ⟨t, e⟩ := hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact .inr (.inr ⟨z, t, rfl, rfl⟩)
  rw [h]
  refine ((isClosed_iUnion_of_finite fun z => ?_).union
    (isClosed_iUnion_of_finite fun z => ?_)).union (isClosed_iUnion_of_finite fun C => ?_)
  · obtain ⟨⟨x, _ | m, c, h₁, h₂⟩, i⟩ := z
    · exact i.elim0
    exact ((isClosed_eq ((continuous_apply i).comp continuous_fst)
      continuous_const).isCompact.image (by fun_prop)).isClosed
  · exact ((isClosed_eq ((continuous_apply z.2).comp continuous_fst)
      continuous_const).isCompact.image (by fun_prop)).isClosed
  · exact (isCompact_range (by fun_prop)).isClosed

theorem isClosed_reaches (N : ℕ) : IsClosed {q : D.Cells × D.Cells | D.Reaches N q.1 q.2} := by
  have := compactSpace_cells D
  induction N with
  | zero => exact isClosed_eq continuous_fst continuous_snd
  | succ N ih =>
    have h : {q : D.Cells × D.Cells | D.Reaches (N + 1) q.1 q.2} =
        (fun w : D.Cells × D.Cells × D.Cells => (w.1, w.2.2)) ''
          {w | (w.1 = w.2.1 ∨ D.CellRel w.1 w.2.1) ∧ D.Reaches N w.2.1 w.2.2} := by
      ext ⟨a, b⟩
      exact ⟨fun ⟨c, h1, h2⟩ => ⟨(a, c, b), ⟨h1, h2⟩, rfl⟩,
        fun ⟨⟨a', c, b'⟩, ⟨h1, h2⟩, e⟩ => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨c, h1, h2⟩⟩
    rw [h]
    refine (IsClosed.isCompact ?_).image (by fun_prop) |>.isClosed
    exact (((isClosed_eq continuous_fst continuous_snd).union D.isClosed_cellRel).preimage
      (by fun_prop : Continuous fun w : D.Cells × D.Cells × D.Cells => (w.1, w.2.1))).inter
      (ih.preimage continuous_snd)

/-- The homotopy colimit of compact Hausdorff spaces over a finite poset is Hausdorff. -/
theorem t2Space_hocolim : T2Space D.Hocolim := by
  have := Fintype.ofFinite P
  have := compactSpace_cells D
  let N := Fintype.card P + 1
  let K : Set (D.Cells × D.Cells) :=
    {q | Quot.mk D.CellRel q.1 = Quot.mk D.CellRel q.2}
  have hK : IsClosed K := by
    have h : K = (fun w : D.Cells × D.Cells × D.Cells => (w.1, w.2.1)) ''
        {w | D.Reaches N w.1 w.2.2 ∧ D.Reaches N w.2.1 w.2.2} := by
      ext ⟨a, b⟩
      constructor
      · intro (h : Quot.mk D.CellRel a = Quot.mk D.CellRel b)
        obtain ⟨a', ha, hra⟩ := D.exists_reaches_isReduced a
        obtain ⟨b', hb, hrb⟩ := D.exists_reaches_isReduced b
        obtain rfl := D.eq_of_mk_eq hra hrb (ha.mk_eq.symm.trans (h.trans hb.mk_eq))
        exact ⟨(a, b, a'), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨⟨a', b', c⟩, ⟨h1, h2⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact h1.mk_eq.trans h2.mk_eq.symm
    rw [h]
    refine (IsClosed.isCompact ?_).image (by fun_prop) |>.isClosed
    exact ((D.isClosed_reaches N).preimage
      (by fun_prop : Continuous fun w : D.Cells × D.Cells × D.Cells => (w.1, w.2.2))).inter
      ((D.isClosed_reaches N).preimage continuous_snd)
  have hclosed : ∀ {s : Set D.Cells}, IsClosed s →
      IsClosed (Quot.mk D.CellRel '' s : Set (Quot D.CellRel)) := by
    intro s hs
    rw [← isQuotientMap_quot_mk.isClosed_preimage,
      show Quot.mk D.CellRel ⁻¹' (Quot.mk D.CellRel '' s) =
        Prod.snd '' (K ∩ Prod.fst ⁻¹' s) from Set.ext fun b =>
          ⟨fun ⟨a, ha, e⟩ => ⟨(a, b), ⟨e, ha⟩, rfl⟩,
            fun ⟨⟨a, _⟩, ⟨e, ha⟩, rfl⟩ => ⟨a, ha, e⟩⟩]
    exact ((hK.inter (hs.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  refine ⟨fun u v huv => ?_⟩
  induction u using Quot.ind with
  | mk a =>
  induction v using Quot.ind with
  | mk b =>
  have hfib : ∀ a, IsClosed {x | Quot.mk D.CellRel a = Quot.mk D.CellRel x} := fun a =>
    hK.preimage (by fun_prop : Continuous fun x : D.Cells => (a, x))
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hfib a).isCompact (hfib b).isCompact
    (disjoint_left.2 fun x ha hb => huv (ha.trans hb.symm))
  refine ⟨(Quot.mk D.CellRel '' Uᶜ)ᶜ, (Quot.mk D.CellRel '' Vᶜ)ᶜ,
    (hclosed hU.isClosed_compl).isOpen_compl, (hclosed hV.isClosed_compl).isOpen_compl,
    fun ⟨x, hx, e⟩ => hx (haU e.symm), fun ⟨x, hx, e⟩ => hx (hbV e.symm),
    disjoint_left.2 fun w hwU hwV => ?_⟩
  induction w using Quot.ind with
  | mk x =>
  exact disjoint_left.1 hUV (by_contra fun h => hwU ⟨x, h, rfl⟩)
    (by_contra fun h => hwV ⟨x, h, rfl⟩)

end HomotopyCoherentDiagram

end Canon.LinkHomology

end
