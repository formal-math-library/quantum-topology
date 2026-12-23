import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RunOrder
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MoveTangle
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleMatch

/-!
# The runs through a disc along the strands of a triangle

Where the crossings over a disc are the corners of a triangle whose ways out end on the rim, its
three strands are runs through the disc, and are numbered from below. A sweep that rests outside
the disc keeps which run is above which.

## Main definitions

* `UnorientedVirtualTangleDiagram.Triangle.level`: the strand of a slot, counted from below.

* `LinkDiagram.Drawing.SameRunOrder`: two drawings have the same three runs from below.

## Main results

* `Link.IsFilling.exists_levelRuns`;
* `LinkCobordism.Sweep.sameRunOrder`.
-/

noncomputable section

open Set Function Sum

namespace Canon

namespace UnorientedVirtualTangleDiagram.Triangle

/-- Whether a slot is one of the upper strand, for a triangle whose first two corners have an even
and an odd first slot and whose third an odd one when `β` holds. -/
def upperAt (ε β : Bool) (x : Slot) : Bool :=
  xor (xor (![false, true, β] x.1) (decide ((x.2 : ℕ) % 2 = 1))) ε

/-- The slot on a side of the triangle that lies on the strand of a slot. -/
def sideSlot (x : Slot) : Slot := (x.1, if (x.2 : ℕ) % 2 = 1 then 1 else 0)

/-- The strand of a slot, counted from below: the number of crossings at which it is upper. -/
def level (ε β : Bool) (x : Slot) : Fin 3 :=
  (if upperAt ε β x then 1 else 0) + if upperAt ε β (side (sideSlot x)) then 1 else 0

theorem level_slide : ∀ ε β x, level ε β (slide x) = level ε β x := by decide

theorem level_side : ∀ ε β x, level ε β (side x) = level ε β x := by decide

theorem level_opposite : ∀ ε β (x : Slot), level ε β (x.1, x.2 + 2) = level ε β x := by decide

theorem not_isOut_sideSlot : ∀ x, ¬IsOut (sideSlot x) := by decide

theorem upperAt_sideSlot : ∀ ε β x, upperAt ε β (sideSlot x) = upperAt ε β x := by decide

theorem exists_slot_level : ∀ ε β l, ∃ x, level ε β x = l ∧ IsOut x := by decide

theorem sideSlot_cases_of_level_eq : ∀ ε β x y, level ε β x = level ε β y →
    sideSlot x = sideSlot y ∨ sideSlot (side (sideSlot x)) = sideSlot y := by decide

theorem level_lt : ∀ ε β (x : Slot), upperAt ε β x = false →
    level ε β x < level ε β (x.1, x.2 + 1) ∧ upperAt ε β (x.1, x.2 + 1) = true := by decide

theorem exists_corner_of_lt : ∀ ε β (i j : Fin 3), i < j → ∃ x : Slot,
    upperAt ε β x = false ∧ level ε β x = i ∧ level ε β (x.1, x.2 + 1) = j := by decide

theorem corner_eq_of_level_eq : ∀ ε β (x y : Slot), upperAt ε β x = false →
    upperAt ε β y = false → level ε β x = level ε β y →
    level ε β (x.1, x.2 + 1) = level ε β (y.1, y.2 + 1) → x.1 = y.1 := by decide

theorem upperAt_eq {ε β : Bool} {base : Fin 3 → Fin 4} (h₀ : (base 0 : ℕ) % 2 = 0)
    (h₁ : (base 1 : ℕ) % 2 = 1) (h₂ : decide ((base 2 : ℕ) % 2 = 1) = β) (x : Slot) :
    upperAt ε β x = decide (((base x.1 + orientSlot ε x.2 : Fin 4) : ℕ) % 2 = 1) := by
  have key : ∀ ε (b r : Fin 4), decide (((b + orientSlot ε r : Fin 4) : ℕ) % 2 = 1) =
      xor (xor (decide ((b : ℕ) % 2 = 1)) (decide ((r : ℕ) % 2 = 1))) ε := by decide
  rw [key, upperAt]
  obtain ⟨k, r⟩ := x
  fin_cases k <;> simp [h₀, h₁, ← h₂]

end UnorientedVirtualTangleDiagram.Triangle

open UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle

namespace LinkDiagram

/-- The upper slots are the odd ones. -/
theorem isUpper_eq_decide {D : LinkDiagram} (x : Fin D.numCrossings × Fin 4) :
    isUpper x = decide ((x.2 : ℕ) % 2 = 1) := by
  obtain ⟨c, r⟩ := x
  exact (by decide : ∀ r : Fin 4,
    (![false, true, false, true] : Fin 4 → Bool) r = decide ((r : ℕ) % 2 = 1)) r

end LinkDiagram

namespace Link.IsFilling

variable {L : Link} {D : LinkDiagram} (V : D.Drawing L) {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
  {e : Fin m → PictureEnd} {T : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  (h : L.IsFilling (.disc c r) e T point ends circle)
  (hesc : ∀ i, ∃ u, L.shadow i u ∉ roundDisc c r)
  (f : Fin T.numCrossings → Fin D.numCrossings) (hf : ∀ x, V.crossingPoint (f x) = point x)
  {ε β : Bool} {v : Fin 3 ↪ Fin T.numCrossings} {base : Fin 3 → Fin 4}
  (h₀ : (base 0 : ℕ) % 2 = 0) (h₁ : (base 1 : ℕ) % 2 = 1)
  (h₂ : decide ((base 2 : ℕ) % 2 = 1) = β)
  (hside : ∀ x, ¬IsOut x → T.edge (cornerPlace (D := T.toUnorientedVirtualTangleDiagram)
    ε v base x) = cornerPlace (D := T.toUnorientedVirtualTangleDiagram) ε v base (side x))
  (hrim : ∀ x, IsOut x →
    ∃ o, T.edge (cornerPlace (D := T.toUnorientedVirtualTangleDiagram) ε v base x) = inr o)

include h hf h₀ h₁ h₂

omit h hf in
private theorem isUpper_cornerSlot (x : Slot) :
    LinkDiagram.isUpper (f (v x.1), base x.1 + orientSlot ε x.2) = upperAt ε β x := by
  rw [LinkDiagram.isUpper_eq_decide, upperAt_eq h₀ h₁ h₂]

include hesc hside in
/-- The visits along one strand of a triangle lie on one run. -/
theorem exists_levelRuns : ∃ X Y : Fin 3 → EuclideanSpace ℝ (Fin 3), ∀ x : Slot,
    L.IsOnRun (openRoundDisc c r) (V.strand (f (v x.1), upperAt ε β x))
      (X (level ε β x)) (Y (level ε β x)) := by
  have hU : IsOpen (openRoundDisc c r) := isOpen_lt (by fun_prop) continuous_const
  have hesc' : ∀ i, ∃ u, L.shadow i u ∉ openRoundDisc c r := fun i =>
    (hesc i).imp fun u hu hd => hu (le_of_lt (α := ℝ) hd)
  have hmem : ∀ x : Slot, L.shadow (V.strand (f (v x.1), upperAt ε β x)).1
      (V.strand (f (v x.1), upperAt ε β x)).2 ∈ openRoundDisc c r := fun x => by
    rw [V.shadow_strand, hf]
    exact h.isPiece.proper.subset _ rfl
  have hall : ∀ l, ∃ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3), ∀ x,
      level ε β x = l →
        L.IsOnRun (openRoundDisc c r) (V.strand (f (v x.1), upperAt ε β x)) z.1 z.2 := fun l => by
    obtain ⟨y, hy, -⟩ := exists_slot_level ε β l
    obtain ⟨a, b, hab⟩ := exists_isOnRun hU hesc' (hmem y)
    refine ⟨(a, b), fun x hx => ?_⟩
    have hvisit : ∀ x : Slot,
        V.strand (f (v x.1), upperAt ε β x) =
          V.strand (f (v (sideSlot x).1), upperAt ε β (sideSlot x)) := fun x => by
      rw [upperAt_sideSlot]
      rfl
    rw [hvisit x]
    rw [hvisit y] at hab
    rcases sideSlot_cases_of_level_eq ε β y x (hy.trans hx.symm) with e | e
    · rwa [e] at hab
    · rw [← e, ← hvisit]
      rw [← isUpper_cornerSlot f h₀ h₁ h₂] at hab ⊢
      exact h.isOnRun_edge V f hf (hside _ (not_isOut_sideSlot y)) hab
  choose z hz using hall
  exact ⟨fun l => (z l).1, fun l => (z l).2, fun x => hz _ x rfl⟩

variable {X Y : Fin 3 → EuclideanSpace ℝ (Fin 3)}
  (hXY : ∀ x : Slot, L.IsOnRun (openRoundDisc c r) (V.strand (f (v x.1), upperAt ε β x))
    (X (level ε β x)) (Y (level ε β x)))

include hXY

/-- A way out leads to the end of the run of its strand if it sets off and to the beginning
otherwise. -/
theorem rim_eq_levelRun {x : Slot} {o : Fin m}
    (ho : T.edge (cornerPlace (D := T.toUnorientedVirtualTangleDiagram) ε v base x) = inr o) :
    (e o).1 = if D.isOutgoing (f (v x.1), base x.1 + orientSlot ε x.2) then Y (level ε β x)
      else X (level ε β x) := by
  refine h.rim_eq_of_isOnRun V f hf ho ?_
  rw [isUpper_cornerSlot f h₀ h₁ h₂]
  exact hXY x

include hside hrim

/-- The ends of the runs of the three strands lie over six points of the rim. -/
theorem injective_shadow_levelRuns : Injective fun z : Fin 3 × Bool =>
    ((((if z.2 then Y else X) z.1) 0, ((if z.2 then Y else X) z.1) 1) : ℝ × ℝ) := by
  let out : Slot → Bool := fun x => D.isOutgoing (f (v x.1), base x.1 + orientSlot ε x.2)
  have hopp : ∀ x : Slot, out (x.1, x.2 + 2) = !out x := fun x => by
    have : ∀ ε (r : Fin 4), orientSlot ε (r + 2) = orientSlot ε r + 2 := by decide
    show D.isOutgoing _ = !D.isOutgoing _
    rw [← D.isOutgoing_opposite, this, ← add_assoc]
    rfl
  have hflip : ∀ x, ¬IsOut x → out (side x) = !out x := fun x hx => by
    have hpts := h.isPiece.arc_flag (inl ⟨v x.1, base x.1 + orientSlot ε x.2⟩)
    simpa [setsOff, tangleArc, ArcCode.crossingPointEquiv, hside x hx,
      h.ends_eq_slotEnd V (hf _), LinkDiagram.Drawing.slotEnd, out] using hpts
  -- an outer slot for each end
  have hex : ∀ z : Fin 3 × Bool, ∃ x o, IsOut x ∧ level ε β x = z.1 ∧ out x = z.2 ∧
      T.edge (cornerPlace (D := T.toUnorientedVirtualTangleDiagram) ε v base x) = inr o := by
    rintro ⟨l, d⟩
    obtain ⟨y, hy, hyo⟩ := exists_slot_level ε β l
    suffices ∃ x, IsOut x ∧ level ε β x = l ∧ out x = d by
      obtain ⟨x, hx, hl, hd⟩ := this
      exact ⟨x, (hrim x hx).choose, hx, hl, hd, (hrim x hx).choose_spec⟩
    by_cases hd : out y = d
    · exact ⟨y, hyo, hy, hd⟩
    have hin : ∀ x : Slot, IsOut x → ¬IsOut (x.1, x.2 + 2) ∧
        IsOut ((side (x.1, x.2 + 2)).1, (side (x.1, x.2 + 2)).2 + 2) := by decide
    refine ⟨_, (hin y hyo).2, ?_, ?_⟩
    · rw [level_opposite, level_side, level_opposite, hy]
    · rw [hopp, hflip _ (hin y hyo).1, hopp]
      revert hd; cases out y <;> cases d <;> simp
  choose x o hx hl hd ho using hex
  have he : ∀ z : Fin 3 × Bool, (e (o z)).1 = (if z.2 then Y else X) z.1 := fun z => by
    rw [h.rim_eq_levelRun V f hf h₀ h₁ h₂ hXY (ho z), hl,
      show D.isOutgoing _ = z.2 from hd z]
    cases z.2 <;> rfl
  intro z z' hzz
  have hoo : o z = o z' := by
    refine h.isPiece.isRimList.injective_shadow h.isPiece.proper.radius_pos ?_
    show (((e (o z)).1 0, (e (o z)).1 1) : ℝ × ℝ) = ((e (o z')).1 0, (e (o z')).1 1)
    rw [he, he]
    exact hzz
  have hxx : x z = x z' :=
    cornerPlace_injective (T.edge.injective ((ho z).trans ((congrArg inr hoo).trans (ho z').symm)))
  exact Prod.ext ((hl z).symm.trans ((congrArg _ hxx).trans (hl z')))
    ((hd z).symm.trans ((congrArg out hxx).trans (hd z')))

end Link.IsFilling

namespace LinkDiagram.Drawing

variable {L L' : Link} {D D' : LinkDiagram}

/-- The two drawings have the same three runs from below: wherever their crossings over the disc
are corners of triangles with the visits of each level on one run, these runs have the same
ends. -/
def SameRunOrder (V : D.Drawing L) (V' : D'.Drawing L') (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ (ε β : Bool) (w : Fin 3 → Fin D.numCrossings) (w' : Fin 3 → Fin D'.numCrossings)
    (X Y X' Y' : Fin 3 → EuclideanSpace ℝ (Fin 3)),
    (∀ y, V.crossingPoint y ∈ openRoundDisc c r → ∃ k, w k = y) →
    (∀ y, V'.crossingPoint y ∈ openRoundDisc c r → ∃ k, w' k = y) →
    (∀ x : Slot, L.IsOnRun (openRoundDisc c r) (V.strand (w x.1, upperAt ε β x))
      (X (level ε β x)) (Y (level ε β x))) →
    (∀ x : Slot, L'.IsOnRun (openRoundDisc c r) (V'.strand (w' x.1, upperAt ε β x))
      (X' (level ε β x)) (Y' (level ε β x))) →
    (Injective fun z : Fin 3 × Bool =>
      ((((if z.2 then Y else X) z.1) 0, ((if z.2 then Y else X) z.1) 1) : ℝ × ℝ)) →
    (Injective fun z : Fin 3 × Bool =>
      ((((if z.2 then Y' else X') z.1) 0, ((if z.2 then Y' else X') z.1) 1) : ℝ × ℝ)) →
    X' = X ∧ Y' = Y

theorem SameRunOrder.symm {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r : ℝ}
    (h : V.SameRunOrder V' c r) : V'.SameRunOrder V c r :=
  fun ε β w w' X Y X' Y' hw hw' hXY hXY' hinj hinj' =>
    (h ε β w' w X' Y' X Y hw' hw hXY' hXY hinj' hinj).imp Eq.symm Eq.symm

end LinkDiagram.Drawing

/-- Two families of three values agree if each ordered pair of one, injective, is an ordered pair
of the other. -/
private theorem eq_of_ordered_pairs {α : Type*} {F G : Fin 3 → α} (hF : Injective F)
    (h : ∀ i j, i < j → ∃ i' j', i' < j' ∧ G i' = F i ∧ G j' = F j) : G = F := by
  have hex : ∀ i, ∃ i', G i' = F i := fun i => by
    rcases eq_or_ne i 2 with rfl | hi
    · obtain ⟨-, j', -, -, hj⟩ := h 1 2 (by decide)
      exact ⟨j', hj⟩
    · obtain ⟨i', -, -, hi', -⟩ := h i 2 (Fin.lt_def.2 (by
        have := i.isLt; have : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e); show (i : ℕ) < 2; omega))
      exact ⟨i', hi'⟩
  choose g hg using hex
  have hgi : Injective g := fun i j e => hF ((hg i).symm.trans ((congrArg G e).trans (hg j)))
  have hG : Injective G := fun a b e => by
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hgi a
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hgi b
    exact congrArg g (hF ((hg i).symm.trans (e.trans (hg j))))
  have hmono : ∀ i j, i < j → g i < g j := fun i j hij => by
    obtain ⟨i', j', hlt, hi, hj⟩ := h i j hij
    rwa [← hG (hi.trans (hg i).symm), ← hG (hj.trans (hg j).symm)]
  have hid : g = id := StrictMono.range_inj (f := g) (g := id) hmono strictMono_id |>.1
    (by rw [range_id]; exact Finite.surjective_of_injective hgi |>.range_eq)
  funext i
  rw [← hg i, hid]
  rfl

namespace LinkCobordism.Sweep

variable {L₀ L₁ L L' : Link} {T₀ : LinkCobordism L₀ L₁} {a b : ℝ} (γ : T₀.Sweep a b L L')
  {D D' : LinkDiagram} (V : D.Drawing L) (V' : D'.Drawing L') {c : ℝ × ℝ} {r : ℝ}

/-- **A resting sweep keeps the order of the three runs.** If the crossings over the disc are at
both times the corners of triangles, their strands from below are runs between the same ends. -/
theorem sameRunOrder
    (hrest : ∀ τ ∈ Icc a b, ∀ z, ((z 0, z 1) : ℝ × ℝ) ∉ openRoundDisc c r →
      (z ∈ (γ.link τ).image ↔ z ∈ L.image))
    (htrans : ∀ τ ∈ Icc a b, ∀ i s, (((γ.link τ).shadow i s).1 - c.1) ^ 2 +
      (((γ.link τ).shadow i s).2 - c.2) ^ 2 = r ^ 2 → (γ.link τ).radialSpeed c i s ≠ 0) :
    V.SameRunOrder V' c r := by
  intro ε β w w' X Y X' Y' hw hw' hXY hXY' hinj _
  have hXne : ∀ {l l'}, X l = X l' → l = l' := fun {l l'} e =>
    congrArg Prod.fst (@hinj (l, false) (l', false) (by
      show (((X l) 0, (X l) 1) : ℝ × ℝ) = ((X l') 0, (X l') 1)
      rw [e]))
  suffices h : (fun l => (X' l, Y' l)) = fun l => (X l, Y l) from
    ⟨funext fun l => congrArg Prod.fst (congrFun h l),
      funext fun l => congrArg Prod.snd (congrFun h l)⟩
  refine eq_of_ordered_pairs (fun l l' e => hXne (congrArg Prod.fst e)) fun i j hij => ?_
  obtain ⟨x, hx, rfl, rfl⟩ := exists_corner_of_lt ε β i j hij
  obtain ⟨-, hu⟩ := level_lt ε β x hx
  have hP := hXY (x.1, x.2 + 1)
  have hQ := hXY x
  rw [hu] at hP
  rw [hx] at hQ
  have hne : ∀ l : Fin 3, X l ≠ Y l := fun l e => by
    simpa using @hinj (l, false) (l, true) (by
      show (((X l) 0, (X l) 1) : ℝ × ℝ) = ((Y l) 0, (Y l) 1)
      rw [e])
  have hcross : Link.planeCross
      (deriv (L.shadow (V.strand (w x.1, true)).1) (V.strand (w x.1, true)).2)
      (deriv (L.shadow (V.strand (w x.1, false)).1) (V.strand (w x.1, false)).2) ≠ 0 :=
    V.generic.transverse _ _ ((V.mem_range _).1 ⟨_, rfl⟩).1 ((V.mem_range _).1 ⟨_, rfl⟩).1
      (V.injective.ne (by simp)) (V.meets _)
  obtain ⟨p', q', hp', hq', hsh', hlt'⟩ := γ.exists_isOnRun_over hrest htrans (hne _) (hne _) hP hQ
    (V.meets _) (V.higher _) hcross (fun p q hp hq hsh hlt => by
      obtain ⟨y, hy₁, hy₂⟩ := V.exists_visits_of_lt hsh.symm hlt
      obtain ⟨k, rfl⟩ := hw y (V.shadow_eq_crossingPoint hy₁ ▸ hq.shadow_mem)
      obtain ⟨z, hz, hzk⟩ : ∃ z : Slot, upperAt ε β z = false ∧ z.1 = k :=
        (by decide : ∀ ε β k, ∃ z : Slot, upperAt ε β z = false ∧ z.1 = k) ε β k
      subst hzk
      obtain ⟨-, hzu⟩ := level_lt ε β z hz
      have hPz := hXY (z.1, z.2 + 1)
      have hQz := hXY z
      rw [hzu] at hPz
      rw [hz] at hQz
      have e₁ := hXne (((hPz.of_curve_eq (V.curve_eq_strand hy₂)).unique hp).1)
      have e₂ := hXne (((hQz.of_curve_eq (V.curve_eq_strand hy₁)).unique hq).1)
      rw [← corner_eq_of_level_eq ε β z x hz hx e₂ e₁]
      exact ⟨V.curve_eq_strand hy₂, V.curve_eq_strand hy₁⟩) (fun s hs t ht => by
      obtain ⟨d, rfl⟩ : ∃ d : Bool, s = (if d then Y else X) (level ε β (x.1, x.2 + 1)) := by
        rcases hs with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨d', rfl⟩ : ∃ d : Bool, t = (if d then Y else X) (level ε β x) := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      exact fun e => hij.ne' (congrArg Prod.fst (@hinj (_, d) (_, d') e)))
  obtain ⟨y, hy₁, hy₂⟩ := V'.exists_visits_of_lt hsh'.symm hlt'
  obtain ⟨k, rfl⟩ := hw' y (V'.shadow_eq_crossingPoint hy₁ ▸ hq'.shadow_mem)
  obtain ⟨z, hz, rfl⟩ : ∃ z : Slot, upperAt ε β z = false ∧ z.1 = k :=
    (by decide : ∀ ε β k, ∃ z : Slot, upperAt ε β z = false ∧ z.1 = k) ε β k
  obtain ⟨hzl, hzu⟩ := level_lt ε β z hz
  have hPz := hXY' (z.1, z.2 + 1)
  have hQz := hXY' z
  rw [hzu] at hPz
  rw [hz] at hQz
  obtain ⟨e₁, e₂⟩ := (hQz.of_curve_eq (V'.curve_eq_strand hy₁)).unique hq'
  obtain ⟨e₃, e₄⟩ := (hPz.of_curve_eq (V'.curve_eq_strand hy₂)).unique hp'
  exact ⟨_, _, hzl, Prod.ext e₁ e₂, Prod.ext e₃ e₄⟩

end LinkCobordism.Sweep

end Canon

end
