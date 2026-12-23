import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Existence
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Return
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Planar

/-!
# A skein function of diagram codes

For parameters `v`, `z` and values `g c` of trivial links with `z g (c + 1) = (v⁻¹ - v) g c`, the
skein function of the state of a code gives a value to the code. On planar codes it satisfies
`v⁻¹ P(D₊) - v P(D₋) = z P(D₀)`.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

include hg in
/-- The recursion for trivial links holds after shifting the count of circles by `k`. -/
lemma shift_rule (k c : ℕ) (hc : 1 ≤ c) :
    z * g (c + 1 + k) = ((↑v⁻¹ : R) - v) * g (c + k) := by
  rw [Nat.add_right_comm c 1 k]
  exact hg _ (by omega)

/-- A skein function on the states with `n` crossings, for `k` free circles. -/
def skeinFunction (n k : ℕ) :
    Equiv.Perm (Fin n × Bool) → Finset (Fin n) → (Fin n → Bool) → R :=
  (SkeinState.exists_isSkeinFunction (X := Fin n) (g := fun c => g (c + k))
    (shift_rule hg k) n).choose

/-- The chosen skein function is a skein function. -/
lemma isSkeinFunction_skeinFunction (n k : ℕ) :
    SkeinState.IsSkeinFunction v z (fun c => g (c + k)) n (skeinFunction hg n k) :=
  (SkeinState.exists_isSkeinFunction (X := Fin n) (g := fun c => g (c + k))
    (shift_rule hg k) n).choose_spec

/-- The value of the skein function on a diagram code. -/
def skeinValue (D : LinkDiagram) : R :=
  skeinFunction hg D.numCrossings D.numFreeCircles D.visitPerm Finset.univ D.upperVisit

/-- The value on a diagram without crossings. -/
lemma skeinValue_of_numCrossings_eq_zero {D : LinkDiagram} (h : D.numCrossings = 0) :
    skeinValue hg D = g D.numFreeCircles := by
  have : IsEmpty (Fin D.numCrossings) := by rw [h]; infer_instance
  have hflat : SkeinState.IsFlat D.visitPerm Finset.univ := fun Z _ =>
    ⟨Z, fun w => isEmptyElim w.1, fun x => isEmptyElim x⟩
  have hts : SkeinState.IsTraversal D.visitPerm [] :=
    ⟨by simp, by simp, fun w => isEmptyElim w.1⟩
  have := (isSkeinFunction_skeinFunction hg _ D.numFreeCircles).value D.visitPerm Finset.univ []
    D.upperVisit hflat (by simp) hts (by simp [SkeinState.IsAscending])
  rw [skeinValue, this, ← hts.length_eq]
  simp

section Switch

variable (D : LinkDiagram) (c : Fin D.numCrossings)

/-- Switching a crossing switches its upper visit. -/
lemma upperVisit_switchCrossing :
    (D.switchCrossing c).upperVisit = SkeinState.switchAt D.upperVisit c := by
  refine funext fun (d : Fin D.numCrossings) => ?_
  by_cases hne : d = c
  · subst hne
    simp [upperVisit, switchCrossing]
  · simp [upperVisit, switchCrossing, SkeinState.switchAt_apply_of_ne hne, hne]

/-- Switching a crossing keeps the successor of each visit. -/
lemma visitPerm_switchCrossing : (D.switchCrossing c).visitPerm = D.visitPerm := by
  let k : Fin D.numCrossings → Fin 4 := fun d =>
    if d = c then (if D.isPositive c then 3 else 1) else 0
  have hin : ∀ w, D.rotateSlots k ((D.switchCrossing c).visitOut w) = D.visitOut w := by
    rintro ⟨d, b⟩
    change Fin D.numCrossings at d
    by_cases hne : d = c
    · subst hne
      cases b <;> cases h : D.isPositive d <;>
        simp [k, visitOut, outSlot, switchCrossing, UnorientedDiagram.rotateSlots, h]
    · cases b <;>
        simp [k, visitOut, outSlot, switchCrossing, UnorientedDiagram.rotateSlots, hne]
  have hvisit : ∀ x, (D.switchCrossing c).slotVisit x = D.slotVisit (D.rotateSlots k x) := by
    rintro ⟨d, s⟩
    change Fin D.numCrossings at d
    by_cases hne : d = c
    · subst hne
      fin_cases s <;> cases h : D.isPositive d <;>
        simp [k, slotVisit, switchCrossing, UnorientedDiagram.rotateSlots, h] <;> rfl
    · simp [k, slotVisit, switchCrossing, UnorientedDiagram.rotateSlots, hne]
      rfl
  refine Equiv.ext fun w => ?_
  show (D.switchCrossing c).slotVisit ((D.switchCrossing c).edge
    ((D.switchCrossing c).visitOut w)) =
    D.slotVisit (D.edge (D.visitOut w))
  rw [hvisit]
  show D.slotVisit (D.rotateSlots k ((D.rotateSlots k).symm
    (D.edge (D.rotateSlots k ((D.switchCrossing c).visitOut w))))) = _
  rw [Equiv.apply_symm_apply, hin]

/-- The value of the switched diagram is that of the skein function at the switched pattern. -/
lemma skeinValue_switchCrossing :
    skeinValue hg (D.switchCrossing c) = skeinFunction hg D.numCrossings D.numFreeCircles
      D.visitPerm Finset.univ (SkeinState.switchAt D.upperVisit c) := by
  rw [← upperVisit_switchCrossing, ← visitPerm_switchCrossing D c]
  rfl

end Switch

section Smooth

variable (D : LinkDiagram) (c : Fin D.numCrossings)

/-- The crossings of the smoothed diagram, as crossings of the diagram. -/
def unskip (i : Fin (D.numCrossings - 1)) : Fin D.numCrossings := ((skipEquiv c).symm i).1

/-- The crossings of the smoothed diagram are distinct crossings of the diagram. -/
lemma unskip_injective : Function.Injective (D.unskip c) :=
  Subtype.val_injective.comp (skipEquiv c).symm.injective

/-- The crossings of the smoothed diagram are all but `c`. -/
lemma mem_range_unskip {d : Fin D.numCrossings} : d ∈ Set.range (D.unskip c) ↔ d ≠ c :=
  ⟨fun ⟨i, hi⟩ => hi ▸ ((skipEquiv c).symm i).2,
    fun h => ⟨skipEquiv c ⟨d, h⟩, by simp [unskip]⟩⟩

/-- The exit of a visit of the smoothed diagram is that of the same visit of the diagram. -/
lemma visitOut_smooth (w : Fin (D.numCrossings - 1) × Bool) :
    ((D.slotsAway c).symm ((D.smooth c).visitOut w)).1 =
      D.visitOut (Prod.map (D.unskip c) id w) := by
  obtain ⟨i, b⟩ := w
  simp [UnorientedDiagram.slotsAway, Equiv.prodSubtypeFstEquivSubtypeProd, visitOut, unskip,
    outSlot, smooth]
  rfl

/-- The visit through a slot of the smoothed diagram is that of the same slot of the diagram. -/
lemma slotVisit_smooth (y : Fin (D.numCrossings - 1) × Fin 4) :
    Prod.map (D.unskip c) id ((D.smooth c).slotVisit y) =
      D.slotVisit ((D.slotsAway c).symm y).1 := by
  obtain ⟨i, s⟩ := y
  simp [UnorientedDiagram.slotsAway, Equiv.prodSubtypeFstEquivSubtypeProd, slotVisit, smooth]
  rfl

/-- The smoothed arc at the entry of a visit of `c` leads to the exit of the other visit. -/
lemma visitOut_not (b : Bool) :
    D.visitOut (c, !b) = D.arcPartner (!D.isPositive c) (D.visitIn (c, b)) := by
  cases b <;> cases h : D.isPositive c <;>
    simp [visitIn, visitOut, inSlot, outSlot, UnorientedDiagram.arcPartner,
      UnorientedDiagram.smoothPartner, h]

/-- After smoothing, an incoming slot at `c` leads along its arc and the following edge. -/
lemma smoothPerm_slotVisit {y : Fin D.numCrossings × Fin 4} (hy : y.1 = c)
    (hin : D.isOutgoing y = false) :
    SkeinState.smoothPerm D.visitPerm c (D.slotVisit y) =
      D.slotVisit (D.edge (D.arcPartner (!D.isPositive c) y)) := by
  obtain ⟨d, s⟩ := y
  obtain rfl : d = c := hy
  conv_rhs => rw [← D.visitIn_slotVisit hin]
  obtain ⟨b, hb⟩ : ∃ b, D.slotVisit (d, s) = (d, b) := ⟨_, rfl⟩
  rw [hb, SkeinState.smoothPerm_apply_visit, ← visitOut_not]
  rfl

/-- The successor in the smoothed diagram is the first return of the smoothed successor. -/
lemma isReturn_smooth :
    SkeinState.IsReturn (SkeinState.smoothPerm D.visitPerm c) (D.smooth c).visitPerm
      (D.unskip c) := by
  intro w
  set x := D.visitOut (Prod.map (D.unskip c) id w)
  have hxc : x.1 ≠ c := ((skipEquiv c).symm w.1).2
  have hxo : D.isOutgoing x = true := D.isOutgoing_visitOut _
  have hstart : SkeinState.smoothPerm D.visitPerm c (Prod.map (D.unskip c) id w) =
      D.slotVisit (D.edge x) := by
    rw [SkeinState.smoothPerm_apply_of_ne hxc]
    rfl
  have hend : Prod.map (D.unskip c) id ((D.smooth c).visitPerm w) =
      D.slotVisit (D.bypass c (!D.isPositive c) x) := by
    refine (D.slotVisit_smooth c ((D.smooth c).edge ((D.smooth c).visitOut w))).trans ?_
    show D.slotVisit ((D.slotsAway c).symm ((D.slotsAway c)
      (D.bypassPerm c (!D.isPositive c) ((D.slotsAway c).symm ((D.smooth c).visitOut w))))).1 = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun y => D.slotVisit (D.bypass c (!D.isPositive c) y))
      (D.visitOut_smooth c w)
  show ∃ l, SkeinState.IsPath _ (SkeinState.smoothPerm D.visitPerm c (Prod.map (D.unskip c) id w)) l
      (Prod.map (D.unskip c) id ((D.smooth c).visitPerm w)) ∧ _
  erw [hstart, hend]
  have hav : ∀ u : Fin D.numCrossings × Fin 4, u.1 = c →
      (D.slotVisit u).1 ∉ Set.range (D.unskip c) := fun u hu h =>
    (D.mem_range_unskip c).1 h hu
  have hy : D.isOutgoing (D.edge x) = false := by rw [isOutgoing_edge, hxo]; rfl
  simp only [UnorientedDiagram.bypass]
  split_ifs with h₁ h₂
  · exact ⟨[], rfl, by simp⟩
  · rw [not_not] at h₁
    exact ⟨[_], ⟨rfl, smoothPerm_slotVisit D c h₁ hy⟩,
      List.forall_mem_singleton.2 (hav _ h₁)⟩
  · rw [not_not] at h₁ h₂
    have hy₂ : D.isOutgoing (D.edge (D.arcPartner (!D.isPositive c) (D.edge x))) = false := by
      rw [isOutgoing_edge, D.isOutgoing_arcPartner h₁, hy]; rfl
    exact ⟨[_, _], ⟨rfl, (smoothPerm_slotVisit D c h₁ hy).symm,
      ((congrArg _ (smoothPerm_slotVisit D c h₁ hy)).trans (smoothPerm_slotVisit D c h₂ hy₂) :)⟩,
      List.forall_mem_cons.2 ⟨hav _ h₁, List.forall_mem_singleton.2 (hav _ h₂)⟩⟩

/-- The visit at `c` whose smoothed arc contains a slot. -/
def arcVisit (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  if D.isOutgoing x then D.slotVisit (D.arcPartner (!D.isPositive c) x) else D.slotVisit x

/-- The blocks that avoid the other crossings correspond to the circles released by the smoothing.
-/
lemma length_avoiding_eq_loopsAt {E : List (List (Fin D.numCrossings × Bool))}
    (hE : ∀ b ∈ E, SkeinState.IsBlock (SkeinState.smoothPerm D.visitPerm c) b)
    (hnd : E.flatten.Nodup) (hav : ∀ a ∈ E.flatten, a.1 ∉ Set.range (D.unskip c))
    (hhit : ∀ a, a ∉ E.flatten →
      ∃ u, SkeinState.FirstHit (SkeinState.smoothPerm D.visitPerm c) (D.unskip c) a u) :
    E.length = D.loopsAt c (!D.isPositive c) := by
  classical
  set τ := SkeinState.smoothPerm D.visitPerm c
  set arc := D.arcPartner (!D.isPositive c)
  have hatc : ∀ a ∈ E.flatten, a.1 = c := fun a ha => by
    by_contra h
    exact hav a ha ((D.mem_range_unskip c).2 h)
  have hmemC : ∀ {x y}, y ∈ closureUnder D.edge arc x ↔ generatedSetoid D.edge arc x y :=
    mem_closureUnder_iff D.edge.injective
      (Function.Involutive.injective (D.arcPartner_arcPartner _))
  have hnext : ∀ a : Fin D.numCrossings × Bool, a.1 = c →
      generatedSetoid D.edge arc (D.visitIn a) (D.visitIn (τ a)) := by
    rintro ⟨d, b⟩ (rfl : d = c)
    have hin := D.isOutgoing_visitIn (d, b)
    have hout : D.isOutgoing (D.edge (arc (D.visitIn (d, b)))) = false := by
      rw [isOutgoing_edge, D.isOutgoing_arcPartner (x := D.visitIn (d, b)) (c := d) rfl, hin]
      rfl
    have := smoothPerm_slotVisit D d rfl hin
    rw [slotVisit_visitIn] at this
    rw [this, D.visitIn_slotVisit hout]
    exact .trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl))
  have hblock : ∀ b ∈ E, ∀ a ∈ b, ∀ a' ∈ b,
      generatedSetoid D.edge arc (D.visitIn a) (D.visitIn a') := by
    intro b hb a ha a' ha'
    obtain ⟨k, rfl⟩ := ((hE b hb).sameCycle ha ha').exists_nat_pow_eq
    clear ha'
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact .trans _ _ _ ih (hnext _ (hatc _ (List.mem_flatten.2 ⟨b, hb,
        (SkeinState.apply_pow_mem_iff (fun _ => (hE b hb).apply_mem_iff) k).2 ha⟩)))
  let K : List (Fin D.numCrossings × Bool) → Fin D.numCrossings × Fin 4 → Prop := fun b x =>
    x.1 = c ∧ D.arcVisit c x ∈ b
  have hKedge : ∀ b ∈ E, ∀ x, K b x → K b (D.edge x) := by
    rintro b hb x ⟨hxc, hxb⟩
    have hab : ∀ a ∈ b, a.1 = c := fun a ha => hatc a (List.mem_flatten.2 ⟨b, hb, ha⟩)
    cases hx : D.isOutgoing x
    · simp only [arcVisit, hx, Bool.false_eq_true, if_false] at hxb
      obtain ⟨a, rfl⟩ : ∃ a, x = D.visitIn a := ⟨_, (D.visitIn_slotVisit hx).symm⟩
      rw [slotVisit_visitIn] at hxb
      obtain ⟨a₀, rfl⟩ : ∃ a₀, a = τ a₀ := ⟨τ.symm a, (τ.apply_symm_apply a).symm⟩
      have h₀ : a₀ ∈ b := (hE b hb).apply_mem_iff.1 hxb
      obtain ⟨d, β⟩ := a₀
      obtain rfl : d = c := hab _ h₀
      have e : D.edge (D.visitIn (τ (d, β))) = D.visitOut (d, !β) := by
        show D.edge (D.visitIn (SkeinState.smoothPerm D.visitPerm d (d, β))) = _
        rw [SkeinState.smoothPerm_apply_visit, visitIn_visitPerm, D.edge_edge]
      rw [e]
      refine ⟨rfl, ?_⟩
      rw [arcVisit, if_pos (D.isOutgoing_visitOut _), visitOut_not, D.arcPartner_arcPartner,
        slotVisit_visitIn]
      exact h₀
    · simp only [arcVisit, hx, if_true] at hxb
      have hin : D.isOutgoing (arc x) = false := by rw [D.isOutgoing_arcPartner hxc, hx]; rfl
      have := smoothPerm_slotVisit D c (show (arc x).1 = c from hxc) hin
      rw [D.arcPartner_arcPartner] at this
      have hmem : D.slotVisit (D.edge x) ∈ b := this ▸ (hE b hb).apply_mem_iff.2 hxb
      refine ⟨hab _ hmem, ?_⟩
      simp only [arcVisit, isOutgoing_edge, hx, Bool.not_true, Bool.false_eq_true, if_false]
      exact hmem
  have hKarc : ∀ b x, K b x → K b (arc x) := by
    rintro b x ⟨hxc, hxb⟩
    refine ⟨hxc, ?_⟩
    have ha : D.isOutgoing (arc x) = !D.isOutgoing x := D.isOutgoing_arcPartner hxc
    simp only [arcVisit, ha] at hxb ⊢
    cases hx : D.isOutgoing x <;> simpa [hx, D.arcPartner_arcPartner, arc] using hxb
  have hKclass : ∀ b ∈ E, ∀ x y, generatedSetoid D.edge arc x y → (K b x ↔ K b y) := by
    intro b hb x y h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact ⟨hKedge b hb x, fun h => by simpa [D.edge_edge] using hKedge b hb _ h⟩
      · exact ⟨hKarc b x, fun h => by simpa [D.arcPartner_arcPartner, arc] using hKarc b _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  have hKin : ∀ b ∈ E, ∀ a ∈ b, K b (D.visitIn a) := fun b hb a ha =>
    ⟨hatc a (List.mem_flatten.2 ⟨b, hb, ha⟩), by
      simpa [arcVisit, isOutgoing_visitIn] using ha⟩
  have hhead : ∀ b ∈ E, ∃ a, a ∈ b := fun b hb => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hE b hb).1
    exact ⟨a, List.mem_cons_self ..⟩
  choose hd hhd using hhead
  have hEnd : E.Nodup := by
    have h := List.nodup_flatten.1 hnd
    refine h.2.imp_of_mem fun {b b'} hb _ hdis e => ?_
    subst e
    exact hdis (hhd b hb) (hhd b hb)
  rw [UnorientedDiagram.loopsAt, ← List.toFinset_card_of_nodup hEnd]
  refine Finset.card_bij
    (fun b hb => closureUnder D.edge arc (D.visitIn (hd b (List.mem_toFinset.1 hb)))) ?_ ?_ ?_
  · intro b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun y hy => ?_⟩
    have hb' := List.mem_toFinset.1 hb
    exact ((hKclass b hb' _ _ (hmemC.1 hy)).1 (hKin b hb' _ (hhd b hb'))).1
  · intro b hb b' hb' heq
    have h := List.mem_toFinset.1 hb
    have h' := List.mem_toFinset.1 hb'
    have hy : D.visitIn (hd b' h') ∈ closureUnder D.edge arc (D.visitIn (hd b h)) := by
      rw [heq]
      exact hmemC.2 (.refl _)
    have hmem := ((hKclass b h _ _ (hmemC.1 hy)).1 (hKin b h _ (hhd b h))).2
    simp only [arcVisit, isOutgoing_visitIn, Bool.false_eq_true, if_false,
        slotVisit_visitIn] at hmem
    by_contra hne
    have : Std.Symm (List.Disjoint : List (Fin D.numCrossings × Bool) → _ → Prop) :=
      ⟨fun _ _ h => h.symm⟩
    exact (List.nodup_flatten.1 hnd).2.forall h h' hne hmem (hhd b' h')
  · intro C hC
    obtain ⟨hC, hall⟩ := Finset.mem_filter.1 hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hC
    have hxc : x.1 = c := hall x (hmemC.2 (.refl _))
    obtain ⟨a, ha⟩ : ∃ a, generatedSetoid D.edge arc x (D.visitIn a) := by
      cases hx : D.isOutgoing x
      · exact ⟨D.slotVisit x, by rw [D.visitIn_slotVisit hx]⟩
      · have hin : D.isOutgoing (arc x) = false := by rw [D.isOutgoing_arcPartner hxc, hx]; rfl
        exact ⟨D.slotVisit (arc x), by
          rw [D.visitIn_slotVisit hin]; exact .rel _ _ (Or.inr rfl)⟩
    have haE : a ∈ E.flatten := by
      by_contra hna
      obtain ⟨u, l, hl, -⟩ := hhit a hna
      have : ∀ (l : List (Fin D.numCrossings × Bool)) (a a' : Fin D.numCrossings × Bool),
          SkeinState.IsPath τ a l a' → generatedSetoid D.edge arc x (D.visitIn a) →
          generatedSetoid D.edge arc x (D.visitIn a') := by
        intro l
        induction l with
        | nil => rintro a a' (rfl : a = a') h; exact h
        | cons w l ih =>
          rintro a a' ⟨rfl, hl⟩ h
          exact ih _ _ hl (.trans _ _ _ h (hnext _ (hall _ (hmemC.2 h))))
      exact ((skipEquiv c).symm u.1).2 (hall _ (hmemC.2 (this l _ _ hl ha)))
    obtain ⟨b, hb, hab⟩ := List.mem_flatten.1 haE
    refine ⟨b, List.mem_toFinset.2 hb, ?_⟩
    ext y
    have hax := (generatedSetoid D.edge arc).trans' ha (hblock b hb a hab _ (hhd b hb))
    exact ⟨fun h => hmemC.2 (Relation.EqvGen.trans _ _ _ hax (hmemC.1 h)),
      fun h => hmemC.2 (Relation.EqvGen.trans _ _ _ (.symm _ _ hax) (hmemC.1 h))⟩

/-- The skein relation at a crossing of a planar code. -/
theorem skeinValue_skein (hD : D.IsPlanar) (h₀ : (D.smooth c).IsPlanar)
    (hc : D.isPositive c = true) :
    (↑v⁻¹ : R) * skeinValue hg D - (v : R) * skeinValue hg (D.switchCrossing c) =
      z * skeinValue hg (D.smooth c) := by
  classical
  have hflat := D.isFlat_visitPerm hD
  have hF := isSkeinFunction_skeinFunction hg D.numCrossings D.numFreeCircles
  have hF' := isSkeinFunction_skeinFunction hg (D.smooth c).numCrossings
    (D.smooth c).numFreeCircles
  have hrel := hF.skein _ _ hflat (by simp) c (Finset.mem_univ c) D.upperVisit
    (by simp [upperVisit, hc])
  rw [skeinValue_switchCrossing]
  rw [Units.val_neg, neg_mul, ← sub_eq_add_neg] at hrel
  refine hrel.trans ?_
  simp only [SkeinState.smoothTerm]
  congr 1
  have hret := D.isReturn_smooth c
  obtain ⟨E, hE, hnd, hav, hhit⟩ := hret.exists_avoiding
  have hlen := D.length_avoiding_eq_loopsAt c hE hnd hav hhit
  have hmap : (Finset.univ : Finset (Fin (D.numCrossings - 1))).map
      ⟨D.unskip c, D.unskip_injective c⟩ = Finset.univ.erase c := by
    ext d
    simpa using D.mem_range_unskip c (d := d)
  rw [← hmap]
  refine (hF.eq_of_isReturn hF' (D.unskip_injective c) (fun k => congrArg g ?_) hE hnd hav hhit
    hret (hmap ▸ hflat.smooth (Finset.mem_univ c)) ((D.smooth c).isFlat_visitPerm h₀)
    ?_ ?_ D.upperVisit).trans ?_
  · show k + E.length + D.numFreeCircles =
      k + (D.numFreeCircles + D.loopsAt c (!D.isPositive c))
    omega
  · exact (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (Nat.sub_le _ _))
  · exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  · rfl

end Smooth

end LinkDiagram

end Canon
