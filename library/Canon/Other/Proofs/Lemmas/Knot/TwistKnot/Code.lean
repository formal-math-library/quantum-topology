import Canon.Other.Proofs.Knot.Families.TwoBridge

/-!
# The codes of double twist diagrams

The edges of a sum and of a closure of tangles are read off from those of the summands, with the
crossings named by their positions in `ℕ`. So the band of an integer tangle is a chain, and the
double twist diagram `J(±2, l)` is such a band with two more crossings.

## Main result

* `Canon.UnorientedVirtualTangleDiagram.doubleTwistDiagram_slotCode`
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

variable {b : ℕ}

/-- An edge that meets neither of the joined ends stays. -/
theorem joinLastEnds_edge (P : UnorientedVirtualTangleDiagram (b + 2))
    {x y : (Fin P.numCrossings × Fin 4) ⊕ Fin b}
    (h : P.edge (keepEnds _ x) = keepEnds _ y) : P.joinLastEnds.edge x = y := by
  show dropEnds x (P.throughJoin x) = y
  have hp := keepEnds_ne (n := P.numCrossings) y (⟨b, by omega⟩ : Fin (b + 2)) le_rfl
  have hq := keepEnds_ne (n := P.numCrossings) y (⟨b + 1, by omega⟩ : Fin (b + 2)) (by simp)
  simp [throughJoin, h, hp, hq, dropEnds_keepEnds]

/-- An edge into the first of the joined ends runs on from the second. -/
theorem joinLastEnds_edge_fst (P : UnorientedVirtualTangleDiagram (b + 2))
    {x y : (Fin P.numCrossings × Fin 4) ⊕ Fin b}
    (h : P.edge (keepEnds _ x) = inr ⟨b, by omega⟩)
    (h' : P.edge (inr ⟨b + 1, by omega⟩) = keepEnds _ y) : P.joinLastEnds.edge x = y := by
  show dropEnds x (P.throughJoin x) = y
  simp [throughJoin, h, h', dropEnds_keepEnds]

/-- An edge into the second of the joined ends runs on from the first. -/
theorem joinLastEnds_edge_snd (P : UnorientedVirtualTangleDiagram (b + 2))
    {x y : (Fin P.numCrossings × Fin 4) ⊕ Fin b}
    (h : P.edge (keepEnds _ x) = inr ⟨b + 1, by omega⟩)
    (h' : P.edge (inr ⟨b, by omega⟩) = keepEnds _ y) : P.joinLastEnds.edge x = y := by
  show dropEnds x (P.throughJoin x) = y
  simp [throughJoin, h, h', dropEnds_keepEnds]

/-- A slot or an end, with the crossing named by a natural number. -/
def slotCode {n : ℕ} (z : (Fin n × Fin 4) ⊕ Fin b) : (ℕ × Fin 4) ⊕ Fin b :=
  Sum.map (fun x => ((x.1 : ℕ), x.2)) id z

/-- The edges of a sum, from those of the summands, of which the first has `t` crossings. -/
def sumPort (t : ℕ) (T S : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4) :
    (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4 :=
  let right : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4 := Sum.map (fun y => (t + y.1, y.2)) id
  let fromLeft : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4 := fun z => match z with
    | inr 1 => right (S (inr 0))
    | inr 2 => right (S (inr 3))
    | z => z
  let fromRight : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4 := fun z => match z with
    | inr 0 => T (inr 1)
    | inr 3 => T (inr 2)
    | z => right z
  fun x => match x with
    | inl (c, s) => if c < t then fromLeft (T (inl (c, s))) else fromRight (S (inl (c - t, s)))
    | inr i => if i = 0 ∨ i = 3 then fromLeft (T (inr i)) else fromRight (S (inr i))

/-- The edges of a sum of tangles, through their codes. -/
theorem slotCode_sum_edge (T S : UnorientedVirtualTangleDiagram 4)
    (fT fS : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4)
    (hfT : ∀ z, fT (slotCode z) = slotCode (T.edge z))
    (hfS : ∀ z, fS (slotCode z) = slotCode (S.edge z))
    (hT : T.edge (inr 1) ≠ inr 2) (hS : S.edge (inr 0) ≠ inr 3)
    (x : (Fin (T.sum S).numCrossings × Fin 4) ⊕ Fin 4) :
    sumPort T.numCrossings fT fS (slotCode x) = slotCode ((T.sum S).edge x) := by
  set P := (T.juxtapose S).renumberEnds sumOrder
  let L : (Fin T.numCrossings × Fin 4) ⊕ Fin 4 → (Fin P.numCrossings × Fin 4) ⊕ Fin 8 :=
    fun z => Equiv.sumCongr (Equiv.refl _) sumOrder (juxtaposeEquiv _ _ 4 4 (inl z))
  let R : (Fin S.numCrossings × Fin 4) ⊕ Fin 4 → (Fin P.numCrossings × Fin 4) ⊕ Fin 8 :=
    fun z => Equiv.sumCongr (Equiv.refl _) sumOrder (juxtaposeEquiv _ _ 4 4 (inr z))
  have key : ∀ {α β γ : Type} (e : β ≃ γ) (j : α ≃ β) (σ : Equiv.Perm α) (z : α),
      e.permCongr (j.permCongr σ) (e (j z)) = e (j (σ z)) := fun e j σ z => by
    simp [Equiv.permCongr_apply]
  have hL : ∀ z, P.edge (L z) = L (T.edge z) := fun z =>
    key _ (juxtaposeEquiv _ _ 4 4) (Equiv.sumCongr T.edge S.edge) (inl z)
  have hR : ∀ z, P.edge (R z) = R (S.edge z) := fun z =>
    key _ (juxtaposeEquiv _ _ 4 4) (Equiv.sumCongr T.edge S.edge) (inr z)
  have hT' : T.edge (inr 2) ≠ inr 1 := fun h => hT (by rw [← h, T.edge_edge])
  have hS' : S.edge (inr 3) ≠ inr 0 := fun h => hS (by rw [← h, S.edge_edge])
  have nT1 := T.edge_ne (inr 1)
  have nT2 := T.edge_ne (inr 2)
  have nS0 := S.edge_ne (inr 0)
  have nS3 := S.edge_ne (inr 3)
  let k2 : (Fin (T.sum S).numCrossings × Fin 4) ⊕ Fin 4 → (Fin P.numCrossings × Fin 4) ⊕ Fin 8 :=
    fun z => keepEnds _ (keepEnds _ z)
  have outT : ∀ z, z ≠ inr 1 → z ≠ inr 2 → ∃ y, L z = k2 y ∧ slotCode y = slotCode z := by
    rintro (⟨c, s⟩ | i) h1 h2
    · exact ⟨inl (Fin.castAdd _ c, s), rfl, rfl⟩
    · fin_cases i
      · exact ⟨inr 0, rfl, rfl⟩
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact ⟨inr 3, rfl, rfl⟩
  have outS : ∀ z, z ≠ inr 0 → z ≠ inr 3 → ∃ y, R z = k2 y ∧
      slotCode y = Sum.map (fun y => (T.numCrossings + y.1, y.2)) id (slotCode z) := by
    rintro (⟨c, s⟩ | i) h0 h3
    · exact ⟨inl (Fin.natAdd _ c, s), rfl, rfl⟩
    · fin_cases i
      · exact absurd rfl h0
      · exact ⟨inr 1, rfl, rfl⟩
      · exact ⟨inr 2, rfl, rfl⟩
      · exact absurd rfl h3
  -- follow an edge through the two joins
  have step : ∀ (x y) (w : (Fin P.numCrossings × Fin 4) ⊕ Fin 8),
      P.edge (k2 x) = w → k2 y = (if w = inr 4 then P.edge (inr 5) else if w = inr 5 then
        P.edge (inr 4) else if w = inr 6 then P.edge (inr 7) else if w = inr 7 then P.edge (inr 6)
        else w) → (T.sum S).edge x = y := by
    intro x y w hw hy
    show P.joinLastEnds.joinLastEnds.edge x = y
    by_cases h4 : w = inr 4
    · rw [if_pos h4] at hy
      refine joinLastEnds_edge_fst _ (joinLastEnds_edge _ (hw.trans h4)) ?_
      exact joinLastEnds_edge _ hy.symm
    rw [if_neg h4] at hy
    by_cases h5 : w = inr 5
    · rw [if_pos h5] at hy
      refine joinLastEnds_edge_snd _ (joinLastEnds_edge _ (hw.trans h5)) ?_
      exact joinLastEnds_edge _ hy.symm
    rw [if_neg h5] at hy
    refine joinLastEnds_edge _ ?_
    by_cases h6 : w = inr 6
    · rw [if_pos h6] at hy
      exact joinLastEnds_edge_fst _ (hw.trans h6) hy.symm
    rw [if_neg h6] at hy
    by_cases h7 : w = inr 7
    · rw [if_pos h7] at hy
      exact joinLastEnds_edge_snd _ (hw.trans h7) hy.symm
    rw [if_neg h7] at hy
    exact joinLastEnds_edge _ (hw.trans hy.symm)
  have through : ∀ y, k2 y ≠ inr 4 ∧ k2 y ≠ inr 5 ∧ k2 y ≠ inr 6 ∧ k2 y ≠ inr 7 := by
    rintro (y | i)
    · simp [k2, keepEnds]
    · fin_cases i <;> simp [k2, keepEnds]
  -- an edge that starts in `T`
  have fromT : ∀ x z, k2 x = L z → ∃ y, (T.sum S).edge x = y ∧ slotCode y =
      match fT (slotCode z) with
      | inr 1 => Sum.map (fun y => (T.numCrossings + y.1, y.2)) id (fS (inr 0))
      | inr 2 => Sum.map (fun y => (T.numCrossings + y.1, y.2)) id (fS (inr 3))
      | z => z := by
    intro x z hx
    rw [hfT, show inr 0 = slotCode (n := S.numCrossings) (inr (0 : Fin 4)) from rfl, hfS,
      show inr 3 = slotCode (n := S.numCrossings) (inr (3 : Fin 4)) from rfl, hfS]
    by_cases h1 : T.edge z = inr 1
    · obtain ⟨y, hy, ey⟩ := outS (S.edge (inr 0)) nS0 hS
      refine ⟨y, step x y _ (by rw [hx, hL, h1]) ?_, by rw [h1]; exact ey⟩
      exact hy.symm.trans ((hR (inr 0)).symm.trans (by rfl))
    by_cases h2 : T.edge z = inr 2
    · obtain ⟨y, hy, ey⟩ := outS (S.edge (inr 3)) hS' nS3
      refine ⟨y, step x y _ (by rw [hx, hL, h2]) ?_, by rw [h2]; exact ey⟩
      exact hy.symm.trans ((hR (inr 3)).symm.trans (by rfl))
    obtain ⟨y, hy, ey⟩ := outT _ h1 h2
    obtain ⟨n4, n5, n6, n7⟩ := through y
    refine ⟨y, step x y (k2 y) (by rw [hx, hL, hy]) (by simp [n4, n5, n6, n7]), ey.trans ?_⟩
    rcases hz : T.edge z with w | i
    · rfl
    · rw [hz] at h1 h2
      fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  -- an edge that starts in `S`
  have fromS : ∀ x z, k2 x = R z → ∃ y, (T.sum S).edge x = y ∧ slotCode y =
      match fS (slotCode z) with
      | inr 0 => fT (inr 1)
      | inr 3 => fT (inr 2)
      | z => Sum.map (fun y => (T.numCrossings + y.1, y.2)) id z := by
    intro x z hx
    rw [hfS, show inr 1 = slotCode (n := T.numCrossings) (inr (1 : Fin 4)) from rfl, hfT,
      show inr 2 = slotCode (n := T.numCrossings) (inr (2 : Fin 4)) from rfl, hfT]
    by_cases h0 : S.edge z = inr 0
    · obtain ⟨y, hy, ey⟩ := outT (T.edge (inr 1)) nT1 hT
      refine ⟨y, step x y _ (by rw [hx, hR, h0]) ?_, by rw [h0]; exact ey⟩
      exact hy.symm.trans ((hL (inr 1)).symm.trans (by rfl))
    by_cases h3 : S.edge z = inr 3
    · obtain ⟨y, hy, ey⟩ := outT (T.edge (inr 2)) hT' nT2
      refine ⟨y, step x y _ (by rw [hx, hR, h3]) ?_, by rw [h3]; exact ey⟩
      exact hy.symm.trans ((hL (inr 2)).symm.trans (by rfl))
    obtain ⟨y, hy, ey⟩ := outS _ h0 h3
    obtain ⟨n4, n5, n6, n7⟩ := through y
    refine ⟨y, step x y (k2 y) (by rw [hx, hR, hy]) (by simp [n4, n5, n6, n7]), ey.trans ?_⟩
    rcases hz : S.edge z with w | i
    · rfl
    · rw [hz] at h0 h3
      fin_cases i <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h3
  rcases x with ⟨c, s⟩ | i
  · obtain ⟨c', rfl⟩ | ⟨c', rfl⟩ : (∃ c', c = Fin.castAdd S.numCrossings c') ∨
        ∃ c', c = Fin.natAdd T.numCrossings c' := by
      induction c using Fin.addCases with
      | left c => exact .inl ⟨c, rfl⟩
      | right c => exact .inr ⟨c, rfl⟩
    · obtain ⟨y, hy, ey⟩ := fromT (inl (Fin.castAdd _ c', s)) (inl (c', s)) rfl
      rw [hy, ey]
      simp [sumPort, slotCode]
    · obtain ⟨y, hy, ey⟩ := fromS (inl (Fin.natAdd _ c', s)) (inl (c', s)) rfl
      rw [hy, ey]
      simp [sumPort, slotCode]
  · match i with
    | 0 => obtain ⟨y, hy, ey⟩ := fromT (inr 0) (inr 0) rfl; rw [hy, ey]; rfl
    | 1 => obtain ⟨y, hy, ey⟩ := fromS (inr 1) (inr 1) rfl; rw [hy, ey]; rfl
    | 2 => obtain ⟨y, hy, ey⟩ := fromS (inr 2) (inr 2) rfl; rw [hy, ey]; rfl
    | 3 => obtain ⟨y, hy, ey⟩ := fromT (inr 3) (inr 3) rfl; rw [hy, ey]; rfl

/-- The tangle has `n` crossings and the edges `f`. -/
def HasSlotCode {b : ℕ} (T : UnorientedVirtualTangleDiagram b) (n : ℕ)
    (f : (ℕ × Fin 4) ⊕ Fin b → (ℕ × Fin 4) ⊕ Fin b) : Prop :=
  T.numCrossings = n ∧ ∀ z, f (slotCode z) = slotCode (T.edge z)

/-- Only the values on the slots of the tangle matter. -/
theorem HasSlotCode.congr {T : UnorientedVirtualTangleDiagram 4} {n : ℕ}
    {f g : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4} (h : T.HasSlotCode n f)
    (hc : ∀ c < n, ∀ s, f (inl (c, s)) = g (inl (c, s))) (he : ∀ i, f (inr i) = g (inr i)) :
    T.HasSlotCode n g := by
  refine ⟨h.1, fun z => ?_⟩
  rw [← h.2 z]
  rcases z with ⟨c, s⟩ | i
  · exact (hc c (h.1 ▸ c.isLt) s).symm
  · exact (he i).symm

/-- The code of a sum. -/
theorem HasSlotCode.sum {T S : UnorientedVirtualTangleDiagram 4} {t s : ℕ}
    {f g : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4} (hT : T.HasSlotCode t f)
    (hS : S.HasSlotCode s g) (h1 : f (inr 1) ≠ inr 2) (h0 : g (inr 0) ≠ inr 3) :
    (T.sum S).HasSlotCode (t + s) (sumPort t f g) := by
  obtain ⟨rfl, hf⟩ := hT
  obtain ⟨rfl, hg⟩ := hS
  refine ⟨rfl, slotCode_sum_edge T S f g hf hg (fun h => h1 ?_) (fun h => h0 ?_)⟩
  · have := hf (inr 1)
    rwa [h] at this
  · have := hg (inr 0)
    rwa [h] at this

/-- The code of a tangle with renumbered ends. -/
theorem HasSlotCode.renumberEnds {b b' : ℕ} {T : UnorientedVirtualTangleDiagram b} {n : ℕ}
    {f : (ℕ × Fin 4) ⊕ Fin b → (ℕ × Fin 4) ⊕ Fin b} (hT : T.HasSlotCode n f)
    (e : Fin b ≃ Fin b') :
    (T.renumberEnds e).HasSlotCode n (Sum.map id e ∘ f ∘ Sum.map id e.symm) := by
  suffices h : ∀ z : (Fin T.numCrossings × Fin 4) ⊕ Fin b',
      Sum.map id e (f (Sum.map id e.symm (slotCode z))) =
        slotCode (Sum.map id e (T.edge (Sum.map id e.symm z))) from ⟨hT.1, h⟩
  intro z
  rw [show Sum.map id e.symm (slotCode z) = slotCode (Sum.map id e.symm z) by
    rcases z with y | i <;> rfl, hT.2]
  rcases T.edge (Sum.map id e.symm z) with y | i <;> rfl

/-- A horizontal band of `n` crossings whose slots are their corners turned by `o`. -/
def bandPort (n : ℕ) (o : Fin 4) : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4
  | inl (c, s) =>
    if s + o = 1 ∨ s + o = 2 then
      if c + 1 = n then inr (s + o) else inl (c + 1, (if s + o = 1 then 0 else 3) - o)
    else if c = 0 then inr (s + o) else inl (c - 1, (if s + o = 0 then 1 else 2) - o)
  | inr i =>
    if n = 0 then inr (![1, 0, 3, 2] i)
    else inl (if i = 0 ∨ i = 3 then 0 else n - 1, i - o)

/-- The code of an integer tangle. -/
theorem hasSlotCode_integerTangle (a : ℤ) :
    (integerTangle a).HasSlotCode a.natAbs (bandPort a.natAbs (if 0 < a then 1 else 0)) := by
  suffices h : ∀ (p : Bool) (n : ℕ),
      ((fun T => T.sum (singleCrossing p))^[n] zeroTangle).HasSlotCode n
        (bandPort n (if p then 1 else 0)) by
    simpa [integerTangle] using h (decide (0 < a)) a.natAbs
  intro p n
  have hS : (singleCrossing p).HasSlotCode 1 (bandPort 1 (if p then 1 else 0)) := by
    refine ⟨rfl, ?_⟩
    cases p <;> rintro (⟨c, s⟩ | i) <;>
      first | (fin_cases c; fin_cases s <;> rfl) | (fin_cases i <;> rfl)
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    rintro (⟨c, s⟩ | i)
    · exact c.elim0
    · fin_cases i <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (ih.sum hS (by simp [bandPort]; split_ifs <;> simp) (by simp [bandPort])).congr
      (fun c hc s => ?_) fun i => ?_
    · rcases eq_or_ne c n with rfl | hcn
      · rcases c with _ | c <;> fin_cases s <;> cases p <;> simp [sumPort, bandPort]
      · have hlt : c < n := by omega
        have hn : n ≠ 0 := by omega
        rcases eq_or_ne (c + 1) n with hl | hl <;> rcases c with _ | c <;> fin_cases s <;>
          cases p <;> simp [sumPort, bandPort, hlt, hlt.ne, hn, hl]
    · rcases n with _ | n <;> fin_cases i <;> cases p <;> simp [sumPort, bandPort]

/-- The edges of a denominator closure, from those of the tangle. -/
def closurePort (f : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4) (y : ℕ × Fin 4) : ℕ × Fin 4 :=
  match f (inl y) with
  | inl w => w
  | inr i => (f (inr (![3, 2, 1, 0] i))).getLeft?.getD y

/-- The code of a denominator closure of a tangle without arcs between its ends. -/
theorem HasSlotCode.denominatorClosure {T : UnorientedVirtualTangleDiagram 4} {n : ℕ}
    {f : (ℕ × Fin 4) ⊕ Fin 4 → (ℕ × Fin 4) ⊕ Fin 4} (hT : T.HasSlotCode n f)
    (hends : ∀ i, ∃ y, f (inr i) = inl y) :
    (denominatorClosure T).numCrossings = n ∧
      ∀ x, closurePort f ((x.1 : ℕ), x.2) =
        ((((denominatorClosure T).edge x).1 : ℕ), ((denominatorClosure T).edge x).2) := by
  obtain ⟨rfl, hf⟩ := hT
  refine ⟨rfl, ?_⟩
  set e : Fin 4 ≃ Fin (2 + 2) :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := by decide
      right_inv := by decide }
  set P := T.renumberEnds e
  set P₂ := P.joinLastEnds
  -- every end leads to a slot
  have hout : ∀ i, ∃ y, T.edge (inr i) = inl y := fun i => by
    obtain ⟨y, hy⟩ := hends i
    rcases hi : T.edge (inr i) with w | j
    · exact ⟨w, rfl⟩
    · have := hf (inr i)
      rw [hi] at this
      exact absurd (hy.symm.trans this) (by simp [slotCode])
  have hP : ∀ z : (Fin T.numCrossings × Fin 4) ⊕ Fin 4,
      P.edge (Sum.map id e z) = Sum.map id e (T.edge z) := fun z => by
    show Sum.map id e (T.edge (Sum.map id e.symm (Sum.map id e z))) = _
    rw [show Sum.map id e.symm (Sum.map id e z) = z by rcases z with y | i <;> simp]
  intro x
  obtain ⟨w, hw⟩ : ∃ w : Fin T.numCrossings × Fin 4,
      (P₂.joinLastEnds (b := 0)).edge (inl x) = inl w ∧
        closurePort f ((x.1 : ℕ), x.2) = ((w.1 : ℕ), w.2) := by
    have hfx := hf (inl x)
    rcases hx : T.edge (inl x) with w | i
    · refine ⟨w, joinLastEnds_edge _ (joinLastEnds_edge _ ?_), ?_⟩
      · exact (hP (inl x)).trans (congrArg (Sum.map id e) hx)
      · rw [hx] at hfx
        simp only [closurePort]
        erw [hfx]
        rfl
    obtain ⟨w, hw⟩ := hout (![3, 2, 1, 0] i)
    have hfi := hf (inr (![3, 2, 1, 0] i))
    rw [hw] at hfi
    refine ⟨w, ?_, ?_⟩
    · have h1 := (hP (inl x)).trans (congrArg (Sum.map id e) hx)
      have h2 := (hP (inr (![3, 2, 1, 0] i))).trans (congrArg (Sum.map id e) hw)
      match i with
      | 0 => exact joinLastEnds_edge_fst _ (joinLastEnds_edge _ h1) (joinLastEnds_edge _ h2)
      | 3 => exact joinLastEnds_edge_snd _ (joinLastEnds_edge _ h1) (joinLastEnds_edge _ h2)
      | 1 => exact joinLastEnds_edge _ (joinLastEnds_edge_fst _ h1 h2)
      | 2 => exact joinLastEnds_edge _ (joinLastEnds_edge_snd _ h1 h2)
    · rw [hx] at hfx
      simp only [closurePort]
      erw [hfx]
      simp only [slotCode, Sum.map_inr, id_eq]
      erw [hfi]
      rfl
  have e0 : (P₂.joinLastEnds (b := 0)).toUnorientedDiagram.edge x = w := by
    show Equiv.sumEmpty _ _ ((P₂.joinLastEnds (b := 0)).edge (inl x)) = w
    rw [hw.1]; rfl
  rw [hw.2]
  exact congrArg (fun y : Fin T.numCrossings × Fin 4 => ((y.1 : ℕ), y.2)) e0.symm

/-- The edges of `J(2, l)`: the crossings `0, …, N - 1` of the horizontal band, whose slots are
their corners turned by `o`, and the two crossings `N` and `N + 1` of the clasp. -/
def twistPort (N : ℕ) (o : Fin 4) (x : ℕ × Fin 4) : ℕ × Fin 4 :=
  if x.1 < N then
    if x.2 + o = 1 then (if x.1 + 1 = N then (N + 1, 1) else (x.1 + 1, 0 - o))
    else if x.2 + o = 2 then (if x.1 + 1 = N then (N, 0) else (x.1 + 1, 3 - o))
    else if x.2 + o = 0 then (if x.1 = 0 then (N + 1, 2) else (x.1 - 1, 1 - o))
    else (if x.1 = 0 then (N, 3) else (x.1 - 1, 2 - o))
  else if x.1 = N then ![(N - 1, 2 - o), (N + 1, 0), (N + 1, 3), (0, 3 - o)] x.2
  else ![(N, 1), (N - 1, 1 - o), (0, 0 - o), (N, 2)] x.2

/-- `twistPort` with the two slots of the clasp turned by `e`. -/
def turnedPort (N : ℕ) (o e : Fin 4) (x : ℕ × Fin 4) : ℕ × Fin 4 :=
  let y := twistPort N o (x.1, x.2 + if x.1 < N then 0 else e)
  (y.1, y.2 - if y.1 < N then 0 else e)

/-- Turning the slots of the band changes the offset. -/
theorem twistPort_turn {N : ℕ} (hN : N ≠ 0) (o d : Fin 4) (c : ℕ) (s : Fin 4) :
    twistPort N o (c, s) =
      let y := twistPort N (o + d) (c, s - if c < N then d else 0)
      (y.1, y.2 + if y.1 < N then d else 0) := by
  have e : ∀ a o d : Fin 4, a - d + (o + d) = a + o := by decide
  have e' : ∀ a o d : Fin 4, a - (o + d) + d = a - o := by decide
  have h0 : 0 < N := Nat.pos_of_ne_zero hN
  obtain hcN | rfl | hcN : c < N ∨ c = N ∨ N < c := by omega
  · simp only [twistPort, hcN, if_true, e]
    split_ifs <;> simp_all [zero_sub] <;> omega
  · fin_cases s <;> simp [twistPort, e', h0, Nat.sub_lt h0 Nat.one_pos]
  · fin_cases s <;> simp [twistPort, e', h0, hcN.not_gt, hcN.ne', Nat.sub_lt h0 Nat.one_pos]

/-- Following the edges of the sums and of the closure in `J(2, l)` gives `twistPort` at the
crossings of the band. -/
theorem closurePort_twist_band {N : ℕ} (hN : N ≠ 0) (o e : Fin 4) {c : ℕ} (hcN : c < N)
    (s : Fin 4) :
    closurePort (sumPort (N + 2)
      (Sum.map id (· + 1) ∘ sumPort N
          (Sum.map id (· + 3) ∘ sumPort 0 (bandPort 0 0) (bandPort N o) ∘ Sum.map id (· + 1))
          (bandPort 2 e) ∘
        Sum.map id (· + 3))
      (bandPort 0 0)) (c, s) = turnedPort N o e (c, s) := by
  obtain ⟨q, rfl⟩ : ∃ q, s = q - o := ⟨s + o, by simp⟩
  have h2 : c < N + 2 := by omega
  rcases eq_or_ne (c + 1) N with hl | hl <;> rcases c with _ | c <;> fin_cases q <;>
    simp [turnedPort, twistPort, closurePort, sumPort, bandPort, hN, hcN, hl, h2] <;>
    (rw [if_pos (by omega)]; simp)

/-- Following the edges of the sums and of the closure in `J(2, l)` gives `twistPort` at every
crossing. -/
theorem closurePort_twist {N : ℕ} (hN : N ≠ 0) (o e : Fin 4) {c : ℕ} (hc : c < N + 2)
    (s : Fin 4) :
    closurePort (sumPort (N + 2)
      (Sum.map id (· + 1) ∘ sumPort N
          (Sum.map id (· + 3) ∘ sumPort 0 (bandPort 0 0) (bandPort N o) ∘ Sum.map id (· + 1))
          (bandPort 2 e) ∘
        Sum.map id (· + 3))
      (bandPort 0 0)) (c, s) = turnedPort N o e (c, s) := by
  obtain hcN | rfl | rfl : c < N ∨ c = N ∨ c = N + 1 := by omega
  · exact closurePort_twist_band hN o e hcN s
  · have h2 : c < c + 2 := by omega
    obtain ⟨q, rfl⟩ : ∃ q, s = q - e := ⟨s + e, by simp⟩
    fin_cases q <;>
      simp [turnedPort, twistPort, closurePort, sumPort, bandPort, hN, h2, Nat.pos_of_ne_zero hN]
  · have h2 : N + 1 < N + 2 ∧ ¬N + 1 < N ∧ N + 1 ≠ N ∧ N + 1 - N = 1 := by omega
    obtain ⟨q, rfl⟩ : ∃ q, s = q - e := ⟨s + e, by simp⟩
    fin_cases q <;>
      simp [turnedPort, twistPort, closurePort, sumPort, bandPort, hN, h2, Nat.pos_of_ne_zero hN]

/-- The code of the double twist diagram `J(k, l)`, `k = ± 2`. -/
theorem doubleTwistDiagram_turnedPort {k l : ℤ} (hk : k.natAbs = 2) (hl : l ≠ 0) :
    (doubleTwistDiagram k l).numCrossings = l.natAbs + 2 ∧
      ∀ x, turnedPort l.natAbs (if l < 0 then 1 else 0) (if k < 0 then 1 else 0)
          ((x.1 : ℕ), x.2) =
        ((((doubleTwistDiagram k l).edge x).1 : ℕ), ((doubleTwistDiagram k l).edge x).2) := by
  set N := l.natAbs with hN
  set o : Fin 4 := if l < 0 then 1 else 0 with ho
  set e : Fin 4 := if k < 0 then 1 else 0 with he'
  have hN0 : N ≠ 0 := by omega
  have e₁ : ⇑(Equiv.addRight (-1 : Fin 4)) = (· + 3) := funext fun i => rfl
  have e₂ : ⇑(Equiv.addRight (-1 : Fin 4)).symm = (· + 1) :=
    funext fun i => by revert i; decide
  have e₃ : ⇑(Equiv.addRight (1 : Fin 4)).symm = (· + 3) := funext fun i => by revert i; decide
  have h0 : (integerTangle 0).HasSlotCode 0 (bandPort 0 0) := by
    simpa using hasSlotCode_integerTangle 0
  have hz : zeroTangle.HasSlotCode 0 (bandPort 0 0) := h0
  have hb : (integerTangle (-l)).HasSlotCode N (bandPort N o) := by
    simpa [hN, ho] using hasSlotCode_integerTangle (-l)
  have hc : (integerTangle (-k)).HasSlotCode 2 (bandPort 2 e) := by
    simpa [he', hk] using hasSlotCode_integerTangle (-k)
  have h1 := (hz.sum hb (by simp [bandPort]) (by simp [bandPort, hN0])).renumberEnds
    (Equiv.addRight (-1 : Fin 4))
  rw [e₁, e₂, Nat.zero_add] at h1
  have h2 := (h1.sum hc (by simp [sumPort, bandPort, hN0]) (by simp [bandPort])).renumberEnds
    (Equiv.addRight (1 : Fin 4))
  rw [e₃, show ⇑(Equiv.addRight (1 : Fin 4)) = (· + 1) from rfl] at h2
  have h3 := h2.sum h0 (by simp [sumPort, bandPort, hN0]) (by simp [bandPort])
  rw [Nat.add_zero] at h3
  obtain ⟨hn, he⟩ := h3.denominatorClosure fun i => by
    fin_cases i <;> simp [sumPort, bandPort, hN0]
  refine ⟨hn, fun x => ?_⟩
  exact (closurePort_twist hN0 o e (c := (x.1 : ℕ)) (lt_of_lt_of_eq x.1.isLt hn) x.2).symm.trans
    (he x)

/-- The code of the double twist diagram `J(2, l)`. -/
theorem doubleTwistDiagram_slotCode {l : ℤ} (hl : l ≠ 0) :
    (doubleTwistDiagram 2 l).numCrossings = l.natAbs + 2 ∧
      ∀ x, twistPort l.natAbs (if l < 0 then 1 else 0) ((x.1 : ℕ), x.2) =
        ((((doubleTwistDiagram 2 l).edge x).1 : ℕ), ((doubleTwistDiagram 2 l).edge x).2) := by
  obtain ⟨hn, he⟩ := doubleTwistDiagram_turnedPort (k := 2) rfl hl
  refine ⟨hn, fun x => Eq.trans ?_ (he x)⟩
  simp [turnedPort]

end Canon.UnorientedVirtualTangleDiagram
