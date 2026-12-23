import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalRow
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalComb

/-!
# Combs as paths of forks with affine colours

The comb at a point of the lattice of a row of petals is a path of forks whose colours are affine
in the point. Conversely a path with the slots of that row, the colour of one petal changed by a
constant, is the comb at a shifted point.

## Main definitions

* `Canon.StrandPoint.bundlePath`: the path of the comb.

## Main results

* `Canon.StrandPoint.pathElement_bundlePath`
* `Canon.StrandPoint.exists_shift_pathElement`
-/

noncomputable section

namespace Canon.StrandPoint

open ForkLabel AffineForm StrandShift

variable {g : ℕ} (j : ℕ)

/-- The colour of bundle `t`. -/
def bundleColour (t : ℕ) : AffineForm (Fin g ⊕ Fin (2 * g - 3)) :=
  if h : t / 2 < g then coord (.inl ⟨t / 2, h⟩) else 0

/-- Half of the colour of the path before bundle `t`, less that of the bundle if `t` is odd. -/
def halfPath (l : ℕ) (t : ℕ) : AffineForm (Fin g ⊕ Fin (2 * g - 3)) :=
  if h₀ : t = 0 then ofInt ((j / 2 : ℕ) : ℤ) else if h₁ : t = 1 then ofInt ((l : ℤ) - (j / 2 : ℕ))
  else if h : t < 2 * g - 1 then coord (.inr ⟨t - 2, by omega⟩) else 0

/-- The colour of the path before bundle `t`. -/
def pathForm (l : ℕ) (t : ℕ) : AffineForm (Fin g ⊕ Fin (2 * g - 3)) :=
  (if t % 2 = 1 then bundleColour t else 0) + (halfPath j l t + halfPath j l t)

/-- The fork at bundle `t`. -/
def bundleLabel (l : ℕ) (t : ℕ) : ForkLabel (Fin g ⊕ Fin (2 * g - 3)) where
  x := halfPath j l t + halfPath j l (t + 1)
  y := (if t % 2 = 1 then bundleColour t else 0) + halfPath j l t - halfPath j l (t + 1)
  z := (if t % 2 = 1 then 0 else bundleColour t) + halfPath j l (t + 1) - halfPath j l t

/-- The bundle and the linear part of the colour after it. -/
def bundleSlot (t : ℕ) : AffineForm (Fin g ⊕ Fin (2 * g - 3)) × (Fin g ⊕ Fin (2 * g - 3) → ℤ) :=
  (bundleColour t, (pathForm j 0 (t + 1)).2)

/-- The path of the first `n` bundles. -/
def bundlePath (l n : ℕ) : List (ForkLabel (Fin g ⊕ Fin (2 * g - 3))) :=
  (List.range n).map (bundleLabel j l)

variable {j}

theorem bundleLabel_x_add_y (l t : ℕ) :
    (bundleLabel j l t : ForkLabel (Fin g ⊕ Fin (2 * g - 3))).x + (bundleLabel j l t).y =
      pathForm j l t := by
  simp only [bundleLabel, pathForm]; abel

theorem bundleColour_succ {t : ℕ} (ht : t % 2 = 0) :
    (bundleColour (t + 1) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = bundleColour t := by
  simp only [bundleColour, show (t + 1) / 2 = t / 2 by omega]

theorem bundleLabel_x_add_z (l t : ℕ) :
    (bundleLabel j l t : ForkLabel (Fin g ⊕ Fin (2 * g - 3))).x + (bundleLabel j l t).z =
      pathForm j l (t + 1) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · simp only [bundleLabel, pathForm, h, show (t + 1) % 2 = 1 by omega, zero_ne_one, if_false,
      if_true, bundleColour_succ h]
    abel
  · simp only [bundleLabel, pathForm, h, show (t + 1) % 2 = 0 by omega, zero_ne_one, if_false,
      if_true]
    abel

theorem slot_bundleLabel (l t : ℕ) :
    (bundleLabel j l t : ForkLabel (Fin g ⊕ Fin (2 * g - 3))).slot = bundleSlot j t := by
  refine Prod.ext ?_ ?_
  · simp only [slot, bundleLabel, bundleSlot]
    split_ifs <;> abel
  · simp only [slot, bundleSlot, bundleLabel_x_add_z, pathForm, halfPath]
    split_ifs <;> simp [ofInt]

theorem pathForm_zero (hj : Even j) (l : ℕ) :
    (pathForm j l 0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = ofInt j := by
  obtain ⟨h, rfl⟩ := hj
  simp [pathForm, halfPath, ofInt, show (h + h) / 2 = h by omega]

/-- The bundles form a path. -/
theorem isPath_bundlePath (hj : Even j) (l : ℕ) : ∀ n : ℕ,
    IsPath (ofInt j : AffineForm (Fin g ⊕ Fin (2 * g - 3))) (bundlePath j l n) ∧
      pathEnd (ofInt j) (bundlePath j l n) = (pathForm j l n :
        AffineForm (Fin g ⊕ Fin (2 * g - 3)))
  | 0 => ⟨trivial, (pathForm_zero hj l).symm⟩
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := isPath_bundlePath hj l n
    simp only [bundlePath, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      isPath_append, pathEnd_append] at h₁ h₂ ⊢
    rw [h₂]
    exact ⟨⟨h₁, bundleLabel_x_add_y l n, trivial⟩, bundleLabel_x_add_z l n⟩

theorem take_bundlePath (l : ℕ) {t n : ℕ} (h : t ≤ n) :
    (bundlePath j l n : List (ForkLabel (Fin g ⊕ Fin (2 * g - 3)))).take t = bundlePath j l t := by
  rw [bundlePath, ← List.map_take, List.take_range, min_eq_left h, bundlePath]

theorem eval_bundleColour (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) {t : ℕ} (h : t / 2 < g) :
    eval σ (bundleColour t : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = σ (.inl ⟨t / 2, h⟩) := by
  simp [bundleColour, h]

theorem eval_pathForm (hj : Even j) (hg : 2 ≤ g) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ)
    (l : Fin (j + 1)) {t : ℕ} (ht : t ≤ 2 * g) :
    eval σ (pathForm j l t) = pathColour j σ l t := by
  obtain ⟨h, rfl⟩ := hj
  have hh : (h + h) / 2 = h := by omega
  simp only [pathForm, halfPath, pathColour, hh]
  split_ifs <;> first
    | omega
    | (simp only [map_add, map_zero, eval_ofInt, eval_coord, zero_add, add_zero]; omega)
    | (simp; done)
    | (have hd : t / 2 < g := by omega
       simp only [map_add, eval_ofInt, eval_coord, eval_bundleColour σ hd, add_zero]
       push_cast
       first
       | omega
       | (rw [show (⟨t / 2, hd⟩ : Fin g) = ⟨g - 1, by omega⟩ from Fin.ext (by simp; omega)])
       | (rw [show (⟨t / 2, hd⟩ : Fin g) = ⟨0, by omega⟩ from Fin.ext (by simp; omega)]; omega))

/-- Well inside the colours the bundles are inside. -/
theorem isInside_bundlePath (hj : Even j) (hg : 2 ≤ g)
    (P : StrandPoint (Fin g ⊕ Fin (2 * g - 3))) (l : Fin (j + 1)) {w : ℕ}
    (hσ : IsInterior j P.r (2 * w) P.σ) :
    ∀ T ∈ bundlePath j l (2 * g), P.IsInside w T := by
  intro T hT
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hT
  rw [List.mem_range] at ht
  have hp := eval_pathForm hj hg P.σ l ht.le
  have hp' := eval_pathForm hj hg P.σ l (show t + 1 ≤ 2 * g by omega)
  rw [← bundleLabel_x_add_y] at hp
  rw [← bundleLabel_x_add_z] at hp'
  have hb : (bundleLabel j (l : ℕ) t).y + (bundleLabel j (l : ℕ) t).z =
      (bundleColour t : AffineForm (Fin g ⊕ Fin (2 * g - 3))) :=
    congrArg Prod.fst (slot_bundleLabel (j := j) (l : ℕ) t)
  have hb' := congrArg (eval P.σ) hb
  rw [map_add, eval_bundleColour P.σ (show t / 2 < g by omega)] at hb'
  obtain ⟨hi, hint⟩ := hσ
  have ha := hi ⟨t / 2, by omega⟩
  simp only [map_add] at hp hp'
  have hl := l.isLt
  by_cases h0 : t = 0
  · subst h0
    obtain ⟨h, rfl⟩ := hj
    have hh : (h + h) / 2 = h := by omega
    have hx : (bundleLabel (h + h) (l : ℕ) 0).x =
        (ofInt (l : ℕ) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) := by
      simp [bundleLabel, halfPath, hh, ofInt]
    have hy : (bundleLabel (h + h) (l : ℕ) 0).y =
        (ofInt ((h + h : ℕ) - (l : ℕ) : ℤ) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) := by
      simp [bundleLabel, halfPath, hh, ofInt]; ring
    refine ⟨hx ▸ isAbove_ofInt w (by omega), hy ▸ isAbove_ofInt w (by omega), .inr ?_, ?_⟩
    all_goals
      simp only [hx, hy, map_add, eval_ofInt, pathColour] at hp hp' hb' ⊢
      push_cast at hp hp' hb' ha ⊢
      omega
  by_cases hlast : t + 1 = 2 * g
  · have hx : (bundleLabel j (l : ℕ) t).x = (0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) := by
      simp [bundleLabel, halfPath, h0, show t ≠ 1 by omega, show ¬t < 2 * g - 1 by omega,
        show ¬t + 1 < 2 * g - 1 by omega]
    have hz : (bundleLabel j (l : ℕ) t).z = (0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) := by
      simp [bundleLabel, halfPath, h0, show t ≠ 1 by omega, show ¬t < 2 * g - 1 by omega,
        show ¬t + 1 < 2 * g - 1 by omega, show t % 2 = 1 by omega]
    refine ⟨hx ▸ .inl ⟨rfl, le_rfl⟩, .inr ?_, hz ▸ .inl ⟨rfl, le_rfl⟩, ?_⟩
    all_goals
      simp only [hx, hz, map_add, map_zero] at hb' ⊢
      push_cast at ha ⊢
      omega
  · have := hint t l (by omega) (by omega)
    simp only at this
    refine ⟨.inr ?_, .inr ?_, .inr ?_, ?_⟩
    all_goals
      simp only [map_add] at *
      push_cast at this ⊢
      omega

/-- A path of bundles with the colours of a comb is that comb behind the idempotent. -/
theorem projection_mul_pathElement {P : StrandPoint (Fin g ⊕ Fin (2 * g - 3))} {w : ℕ}
    {st : List (ForkLabel (Fin g ⊕ Fin (2 * g - 3)))} (hst : IsPath (ofInt j) st)
    (h : ∀ T ∈ st, P.IsInside w T) {σ' : Fin g ⊕ Fin (2 * g - 3) → ℤ} {l : Fin (j + 1)}
    (hlen : st.length = 2 * g)
    (hp : ∀ t ≤ 2 * g, eval P.σ (pathEnd (ofInt j) (st.take t)) = pathColour j σ' l t)
    (hb : ∀ t, ∀ ht : t < st.length, ∀ h : t / 2 < g,
      eval P.σ (st[t]'ht).slot.1 = σ' (.inl ⟨t / 2, h⟩)) :
    P.S.projection (P.A ^ 2) j * P.pathElement st = P.S.comb (P.A ^ 2) j σ' l (2 * g) := by
  suffices ∀ n ≤ 2 * g, P.S.projection (P.A ^ 2) j * P.pathElement (st.take n) =
      P.S.comb (P.A ^ 2) j σ' l n by
    have := this _ le_rfl
    rwa [List.take_of_length_le (by omega)] at this
  intro n hn
  induction n with
  | zero => simp [pathElement, comb]
  | succ n ih =>
    have hlt : n < st.length := by omega
    have hT := h _ (List.getElem_mem hlt)
    have hsplit := List.take_succ_eq_append_getElem hlt
    obtain ⟨hT₁, -⟩ : (st[n]).x + (st[n]).y = pathEnd (ofInt j) (st.take n) ∧ True := by
      have := (isPath_append.1 ((List.take_append_drop (n + 1) st).symm ▸ hst)).1
      rw [hsplit, isPath_append] at this
      exact ⟨this.2.1, trivial⟩
    have hT₂ : (st[n]).x + (st[n]).z = pathEnd (ofInt j) (st.take (n + 1)) := by
      rw [hsplit, pathEnd_append]; rfl
    obtain ⟨hx, hy, hz, -⟩ := hT
    rw [hsplit, pathElement_append, pathElement, pathElement, mul_one, ← mul_assoc,
      ih (by omega), comb, forkElement]
    congr 1
    refine (forkOf_eq (P.A ^ 2) P.S ?_ ?_ ?_).symm
    · rw [← natValue_add hx hy, natValue, hT₁, hp n (by omega)]
    · rw [← natValue_add hy hz, natValue, dif_pos (show n / 2 < g by omega)]
      exact congrArg Int.toNat (hb n hlt (by omega))
    · rw [← natValue_add hx hz, natValue, hT₂, hp (n + 1) hn]

/-- The comb at the point is the path of bundles. -/
theorem pathElement_bundlePath (hj : Even j) (hg : 2 ≤ g)
    (P : StrandPoint (Fin g ⊕ Fin (2 * g - 3))) (l : Fin (j + 1)) {w : ℕ}
    (hσ : IsInterior j P.r (2 * w) P.σ) :
    P.S.projection (P.A ^ 2) j * P.pathElement (bundlePath j l (2 * g)) =
      P.S.comb (P.A ^ 2) j P.σ l (2 * g) := by
  refine projection_mul_pathElement (isPath_bundlePath hj l _).1
    (isInside_bundlePath hj hg P l hσ) (by simp [bundlePath]) (fun t ht => ?_) fun t ht h => ?_
  · rw [take_bundlePath _ ht, (isPath_bundlePath hj l t).2, eval_pathForm hj hg P.σ l ht]
  · simp only [bundlePath, List.getElem_map, List.getElem_range, slot_bundleLabel, bundleSlot,
      eval_bundleColour P.σ h]

/-- A path with the slots of the row, the colour of petal `i` changed, is the comb at a shifted
point. -/
theorem exists_shift_pathElement (hj : Even j) (hg : 2 ≤ g) (i : Fin g) (d : ℤ)
    (st : List (ForkLabel (Fin g ⊕ Fin (2 * g - 3)))) (U : ForkLabel (Fin g ⊕ Fin (2 * g - 3)))
    (hst : IsPath (ofInt j) (st ++ [U])) (he : pathEnd (ofInt j) (st ++ [U]) = 0)
    (hU : U.slot = (0, 0))
    (hl : st.map slot = (List.range (2 * g)).map fun t =>
      (bundleColour t + ofInt (if t / 2 = i then d else 0), (pathForm j 0 (t + 1)).2)) :
    ∃ (s : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)),
      ∀ P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)), (∀ T ∈ st ++ [U], P.IsInside 1 T) →
        P.pathElement (st ++ [U]) = P.S.comb (P.A ^ 2) j (P.σ + s) l (2 * g) ∧
          petalColours (P.σ + s) = Function.update (petalColours P.σ) i
            (P.natValue (coord (.inl i) + ofInt d)) := by
  have hlen : st.length = 2 * g := by simpa using congrArg List.length hl
  rw [isPath_append] at hst
  obtain ⟨hst, hU₁, -⟩ := hst
  rw [pathEnd_append] at he
  -- the forks
  let δ : ℕ → ℤ := fun t => if t / 2 = i then d else 0
  let c : ℕ → ℤ := fun t => (pathEnd (ofInt (j : ℤ)) (st.take t)).1
  have fork : ∀ t, ∀ ht : t < st.length,
      (st[t]).x + (st[t]).y = pathEnd (ofInt (j : ℤ)) (st.take t) ∧
      (st[t]).x + (st[t]).z = pathEnd (ofInt (j : ℤ)) (st.take (t + 1)) ∧
      (st[t]).y + (st[t]).z = bundleColour t + ofInt (δ t) := fun t ht => by
    have hsplit := List.take_succ_eq_append_getElem ht
    refine ⟨?_, ?_, ?_⟩
    · have := (isPath_append.1 ((List.take_append_drop (t + 1) st).symm ▸ hst)).1
      rw [hsplit, isPath_append] at this
      exact this.2.1
    · rw [hsplit, pathEnd_append]; rfl
    · have := congrArg (fun L => L[t]?) hl
      simp only [List.getElem?_map, List.getElem?_range (show t < 2 * g by omega),
        List.getElem?_eq_getElem ht, Option.map_some, Option.some.injEq] at this
      exact congrArg Prod.fst this
  have hlin : ∀ t ≤ 2 * g, (pathEnd (ofInt (j : ℤ)) (st.take t)).2 =
      (pathForm j 0 t : AffineForm (Fin g ⊕ Fin (2 * g - 3))).2 := fun t ht => by
    rcases t with - | t
    · simp [pathEnd, pathForm_zero hj, ofInt]
    · have hlt : t < st.length := by omega
      rw [← (fork t hlt).2.1]
      have := congrArg (fun L => L[t]?) hl
      simp only [List.getElem?_map, List.getElem?_range (show t < 2 * g by omega),
        List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
      simpa [slot] using congrArg Prod.snd this
  have hpar : ∀ t ≤ 2 * g, Even (c t - if t % 2 = 1 then δ t else 0) := fun t ht => by
    induction t with
    | zero => simpa [c, pathEnd, ofInt] using hj
    | succ t ih =>
      obtain ⟨e₁, e₂, e₃⟩ := fork t (by omega)
      have h₁ := congrArg Prod.fst e₁; have h₂ := congrArg Prod.fst e₂
      have h₃ := congrArg Prod.fst e₃
      have hbc : (bundleColour t : AffineForm (Fin g ⊕ Fin (2 * g - 3))).1 = 0 := by
        unfold bundleColour; split_ifs <;> rfl
      simp only [Prod.fst_add, hbc, ofInt, zero_add] at h₁ h₂ h₃
      obtain ⟨k, hk⟩ := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one t with ho | ho
      · have hd : δ (t + 1) = δ t := by simp only [δ, show (t + 1) / 2 = t / 2 by omega]
        simp only [ho, zero_ne_one, if_false, show (t + 1) % 2 = 1 by omega, if_true, c, hd] at hk ⊢
        exact ⟨(st[t]).x.1 - k, by simp only [ofInt] at *; omega⟩
      · simp only [ho, if_true, show (t + 1) % 2 = 0 by omega, zero_ne_one, if_false, c] at hk ⊢
        exact ⟨(st[t]).z.1 + k, by simp only [ofInt] at *; omega⟩
  -- the shift
  let s : Fin g ⊕ Fin (2 * g - 3) → ℤ := Sum.elim (fun m => if m = i then d else 0) fun m =>
    (c (m + 2) - if ((m : ℕ) + 2) % 2 = 1 then δ (m + 2) else 0) / 2
  have h0 : 0 < st.length := by omega
  refine ⟨s, ⟨min (st[0]).x.1.toNat j, by omega⟩, fun P hP => ?_⟩
  have hiU := hP U (by simp)
  have hσb : ∀ t, ∀ h : t / 2 < g, (P.σ + s) (.inl ⟨t / 2, h⟩) =
      eval P.σ (bundleColour t + ofInt (δ t)) := fun t h => by
    simp [s, δ, eval_bundleColour P.σ h, Fin.ext_iff]
  -- the end of the bundles
  have hend : eval P.σ (pathEnd (ofInt (j : ℤ)) st) = 0 := by
    obtain ⟨hUx, hUy, hUz, -⟩ := hiU
    have h₁ := congrArg (eval P.σ) he
    have h₂ := congrArg (eval P.σ) (congrArg Prod.fst hU : U.y + U.z = 0)
    simp only [pathEnd, slot, map_add, map_zero] at h₁ h₂
    have := hUx.nonneg; have := hUy.nonneg; have := hUz.nonneg
    rw [← hU₁, map_add]; omega
  -- the first fork
  obtain ⟨hx0, hy0, hz0⟩ : (st[0]).x.2 = 0 ∧ 0 ≤ (st[0]).x.1 ∧ (st[0]).x.1 ≤ j := by
    obtain ⟨e₁, e₂, e₃⟩ := fork 0 h0
    obtain ⟨hx, hy, -, -⟩ := hP st[0] (List.mem_append_left _ (List.getElem_mem h0))
    have l₁ := congrArg Prod.snd e₁; have l₂ := congrArg Prod.snd e₂
    have l₃ := congrArg Prod.snd e₃
    rw [hlin 1 (by omega)] at l₂
    have hx2 : (st[0]).x.2 = 0 := by
      funext k
      have a₁ := congrFun l₁ k; have a₂ := congrFun l₂ k; have a₃ := congrFun l₃ k
      simp [pathEnd, ofInt, pathForm, halfPath, bundleColour] at a₁ a₂ a₃
      simp only [Pi.zero_apply]
      omega
    have hx' := hx.nonneg
    have hy' := hy.nonneg
    have := congrArg (eval P.σ) e₁
    simp only [map_add, List.take_zero, pathEnd, eval_ofInt] at this
    have hx1 : eval P.σ (st[0]).x = (st[0]).x.1 := by simp [eval_apply, hx2]
    exact ⟨hx2, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [pathElement_append]
    have hU0 : P.pathElement [U] = 1 := by
      obtain ⟨hUx, hUy, hUz, -⟩ := hiU
      have h₁ := congrArg (eval P.σ) he
      have h₂ := congrArg (eval P.σ) (congrArg Prod.fst hU : U.y + U.z = 0)
      simp only [pathEnd, slot, map_add, map_zero] at h₁ h₂
      have := hUx.nonneg; have := hUy.nonneg; have := hUz.nonneg
      simp only [pathElement, forkElement, mul_one, natValue,
        show eval P.σ U.x = 0 by omega, show eval P.σ U.y = 0 by omega,
        show eval P.σ U.z = 0 by omega, Int.toNat_zero]
      rw [P.S.fork_zero P.hδ P.hq (by
        have := (hP U (by simp)).sum_add_le; omega), projection_zero]
    have habs : P.S.projection (P.A ^ 2) j * P.pathElement st = P.pathElement st := by
      obtain ⟨T, rest, rfl⟩ : ∃ T rest, st = T :: rest := List.exists_cons_of_length_pos h0 |>.imp
        fun _ ⟨r, h⟩ => ⟨r, h⟩
      obtain ⟨hT, -⟩ := hst
      obtain ⟨hp', -, -, -, -, hs⟩ := (hP T (by simp)).values hT (b := T.y + T.z) rfl
      rw [natValue_ofInt, Int.toNat_natCast] at hp'
      rw [pathElement, forkElement, ← mul_assoc, P.S.projection_mul_fork P.hδ P.hq hp' (by omega)]
    rw [hU0, mul_one, ← habs]
    refine projection_mul_pathElement hst (fun T hT => hP T (by simp [hT])) hlen (fun t ht => ?_)
      fun t ht h => ?_
    · by_cases ht0 : t = 0
      · subst ht0; simp [pathEnd, pathColour]
      by_cases ht1 : t = 1
      · subst ht1
        obtain ⟨e₁, e₂, e₃⟩ := fork 0 h0
        have a₁ := congrArg (eval P.σ) e₁; have a₂ := congrArg (eval P.σ) e₂
        have a₃ := congrArg (eval P.σ) e₃
        have hx1 : eval P.σ (st[0]).x = (st[0]).x.1 := by simp [eval_apply, hx0]
        have hb0 := hσb 0 (show 0 / 2 < g by omega)
        simp only [map_add, List.take_zero, pathEnd, eval_ofInt, zero_add] at a₁ a₂ a₃ hb0
        simp only [pathColour, one_ne_zero, dite_false, dite_true, show 0 < g by omega]
        rw [show (⟨0, _⟩ : Fin g) = ⟨0 / 2, by omega⟩ from Fin.ext (by simp), hb0]
        push_cast
        omega
      by_cases hlast : t = 2 * g
      · rw [List.take_of_length_le (by omega), hend]
        simp [pathColour, ht0, ht1, show ¬t < 2 * g - 1 by omega, show t ≠ 2 * g - 1 by omega]
      by_cases hpre : t + 1 = 2 * g
      · obtain ⟨e₁, e₂, e₃⟩ := fork t (by omega)
        rw [List.take_of_length_le (show st.length ≤ t + 1 by omega)] at e₂
        have a₁ := congrArg (eval P.σ) e₁; have a₂ := congrArg (eval P.σ) e₂
        have a₃ := congrArg (eval P.σ) e₃
        obtain ⟨hx, -, hz, -⟩ := hP (st[t]) (List.mem_append_left _ (List.getElem_mem _))
        have := hx.nonneg; have := hz.nonneg
        rw [← hσb t (by omega)] at a₃
        simp only [map_add, hend] at a₁ a₂ a₃
        rw [pathColour, dif_neg ht0, dif_neg ht1, dif_neg (by omega),
          dif_pos (show t = 2 * g - 1 ∧ 0 < g by omega),
          show (⟨g - 1, _⟩ : Fin g) = ⟨t / 2, by omega⟩ from Fin.ext (by simp; omega)]
        omega
      · obtain ⟨k, hk⟩ := hpar t ht
        have hev : eval P.σ (pathEnd (ofInt (j : ℤ)) (st.take t)) =
            c t + (eval P.σ (pathForm j 0 t) -
              (pathForm j 0 t : AffineForm (Fin g ⊕ Fin (2 * g - 3))).1) := by
          simp only [eval_apply, hlin t ht, c]; ring
        have hc0 : (pathForm j 0 t : AffineForm (Fin g ⊕ Fin (2 * g - 3))).1 = 0 := by
          simp only [pathForm, halfPath, bundleColour, ht0, ht1, dite_false]
          split_ifs <;> simp [coord]
        have hcol := eval_pathForm hj hg P.σ (0 : Fin (j + 1)) (t := t) ht
        rw [show ((0 : Fin (j + 1)) : ℕ) = 0 from rfl] at hcol
        rw [hev, hc0, hcol]
        simp only [pathColour, ht0, ht1, show t < 2 * g - 1 by omega, dite_false, dite_true,
          Pi.add_apply, s, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
          show t - 2 + 2 = t by omega, δ] at hk ⊢
        rw [hk, show (k + k) / 2 = k by omega]
        split_ifs at hk ⊢ <;> omega
    · rw [hσb t h, ← (fork t ht).2.2]
      rfl
  · funext m
    rcases eq_or_ne m i with rfl | hm
    · simp [petalColours, s, natValue]
    · simp [petalColours, s, hm]

end Canon.StrandPoint

end
