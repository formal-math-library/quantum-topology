import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Knot.Families.RationalTangle

/-!
# A rational tangle as four threaded levels

The crossings of a rational tangle, from the innermost out, are letters on the first three of four
positions, the ends being the positions from right to left: a horizontal band works on the middle
pair and a vertical one on the left pair. Values of the positions at the levels between the
letters that are constant along the threads give the two ends of every edge of the tangle, and of
its denominator closure, one value.

## Main definitions

* `Canon.UnorientedVirtualTangleDiagram.rationalPlatWord`
* `Canon.UnorientedVirtualTangleDiagram.IsThreaded`

## Main results

* `Canon.UnorientedVirtualTangleDiagram.respects_rationalTangleAux`
* `Canon.UnorientedVirtualTangleDiagram.apply_edge_denominatorClosure`
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum

variable {α : Type*} {b b' : ℕ}

/-- The two ends of each edge have one value, slots being valued by the number of their
crossing. -/
def Respects (T : UnorientedVirtualTangleDiagram b) (F : ℕ → Fin 4 → α) (E : Fin b → α) : Prop :=
  ∀ z, Sum.elim (fun x : Fin T.numCrossings × Fin 4 => F x.1 x.2) E (T.edge z) =
    Sum.elim (fun x : Fin T.numCrossings × Fin 4 => F x.1 x.2) E z

theorem Respects.renumberEnds {T : UnorientedVirtualTangleDiagram b} {F : ℕ → Fin 4 → α}
    {E : Fin b' → α} (e : Fin b ≃ Fin b') (h : T.Respects F (E ∘ e)) :
    (T.renumberEnds e).Respects F E := by
  suffices H : ∀ z : (Fin T.numCrossings × Fin 4) ⊕ Fin b',
      Sum.elim (fun x : Fin T.numCrossings × Fin 4 => F x.1 x.2) E
          ((Equiv.sumCongr (Equiv.refl _) e).permCongr T.edge z) =
        Sum.elim (fun x : Fin T.numCrossings × Fin 4 => F x.1 x.2) E z from H
  intro z
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.refl _) e).surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have := h y
  rcases hy : T.edge y with u | i <;> rw [hy] at this <;> rcases y with v | j <;>
    simpa [hy] using this

theorem Respects.joinLastEnds {T : UnorientedVirtualTangleDiagram (b + 2)} {F : ℕ → Fin 4 → α}
    {E : Fin (b + 2) → α} (h : T.Respects F E)
    (hjoin : E ⟨b, by omega⟩ = E ⟨b + 1, by omega⟩) :
    T.joinLastEnds.Respects F fun i => E (Fin.castAdd 2 i) := by
  let val : (Fin T.numCrossings × Fin 4) ⊕ Fin (b + 2) → α :=
    Sum.elim (fun x => F x.1 x.2) E
  have hval : ∀ w, Sum.elim (fun x : Fin T.numCrossings × Fin 4 => F x.1 x.2)
      (fun i : Fin b => E (Fin.castAdd 2 i)) w = val (keepEnds _ w) := by
    rintro (w | w) <;> rfl
  suffices H : ∀ z : (Fin T.numCrossings × Fin 4) ⊕ Fin b,
      val (keepEnds _ (dropEnds z (T.throughJoin z))) = val (keepEnds _ z) from
    fun z => (hval _).trans ((H z).trans (hval _).symm)
  intro z
  rw [(T.throughJoin_spec z).1]
  have h₀ : val (T.edge (keepEnds _ z)) = val (keepEnds _ z) := h _
  unfold throughJoin
  simp only
  split_ifs with h₁ h₂
  · rw [← h₀, h₁]
    exact (h _).trans hjoin.symm
  · rw [← h₀, h₂]
    exact (h _).trans hjoin
  · exact h₀

theorem Respects.juxtapose {T : UnorientedVirtualTangleDiagram b}
    {S : UnorientedVirtualTangleDiagram b'} {F : ℕ → Fin 4 → α} {E : Fin (b + b') → α}
    (hT : T.Respects F fun i => E (Fin.castAdd b' i))
    (hS : S.Respects (fun k => F (T.numCrossings + k)) fun i => E (Fin.natAdd b i)) :
    (T.juxtapose S).Respects F E := by
  suffices H : ∀ z : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (b + b'),
      Sum.elim (fun x : Fin (T.numCrossings + S.numCrossings) × Fin 4 => F x.1 x.2) E
          ((juxtaposeEquiv _ _ b b').permCongr (Equiv.sumCongr T.edge S.edge) z) =
        Sum.elim (fun x : Fin (T.numCrossings + S.numCrossings) × Fin 4 => F x.1 x.2) E z from H
  intro z
  obtain ⟨y, rfl⟩ := (juxtaposeEquiv T.numCrossings S.numCrossings b b').surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases y with y | y
  · have := hT y
    rcases hy : T.edge y with u | i <;> rw [hy] at this <;> rcases y with v | j <;>
      simpa [juxtaposeEquiv, hy] using this
  · have := hS y
    rcases hy : S.edge y with u | i <;> rw [hy] at this <;> rcases y with v | j <;>
      simpa [juxtaposeEquiv, hy] using this

theorem Respects.apply_edge_toUnorientedDiagram {T : UnorientedVirtualTangleDiagram 0}
    {F : ℕ → Fin 4 → α} {E : Fin 0 → α} (h : T.Respects F E)
    (x : Fin T.numCrossings × Fin 4) :
    F (T.toUnorientedDiagram.edge x).1 (T.toUnorientedDiagram.edge x).2 = F x.1 x.2 := by
  have h' := h (inl x)
  change F (Equiv.sumEmpty _ (Fin 0) (T.edge (inl x))).1
    (Equiv.sumEmpty _ (Fin 0) (T.edge (inl x))).2 = _
  rcases hy : T.edge (inl x) with y | i
  · rw [hy] at h'
    exact h'
  · exact i.elim0

/-- The values of a sum come from those of the summands that agree where they are joined. -/
theorem Respects.sum {T S : UnorientedVirtualTangleDiagram 4} {F : ℕ → Fin 4 → α}
    {E E' : Fin 4 → α} (hT : T.Respects F E)
    (hS : S.Respects (fun k => F (T.numCrossings + k)) E') (h₁ : E 1 = E' 0) (h₂ : E 2 = E' 3) :
    (T.sum S).Respects F ![E 0, E' 1, E' 2, E 3] := by
  have hj : (T.juxtapose S).Respects F (Fin.append E E') :=
    .juxtapose (by simpa using hT) (by convert hS using 1; funext i; exact Fin.append_right E E' i)
  have hr : ((T.juxtapose S).renumberEnds sumOrder).Respects F
      ![E 0, E' 1, E' 2, E 3, E 1, E' 0, E 2, E' 3] := by
    refine .renumberEnds _ ?_
    convert hj using 1
    funext i
    fin_cases i <;> rfl
  have := (hr.joinLastEnds (b := 6) h₂).joinLastEnds (b := 4) h₁
  convert this using 1
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem respects_zeroTangle {F : ℕ → Fin 4 → α} {E : Fin 4 → α} (h₀ : E 0 = E 1)
    (h₂ : E 2 = E 3) : zeroTangle.Respects F E := by
  rintro (⟨c, -⟩ | i)
  · exact c.elim0
  · fin_cases i
    exacts [h₀.symm, h₀, h₂.symm, h₂]

theorem respects_inftyTangle {F : ℕ → Fin 4 → α} {E : Fin 4 → α} (h₀ : E 0 = E 3)
    (h₁ : E 1 = E 2) : inftyTangle.Respects F E :=
  .renumberEnds _ (respects_zeroTangle h₁ h₀.symm)

/-- The values of the ends of a band: below and above the crossings, left and right of it. -/
theorem respects_band {F : ℕ → Fin 4 → α} (positive : Bool) {lo hi : ℕ → α} : ∀ n : ℕ,
    (∀ k < n, ∀ s, F k s = ![lo k, lo (k + 1), hi (k + 1), hi k]
      (s + if positive then 1 else 0)) →
    ((fun T : UnorientedVirtualTangleDiagram 4 => T.sum (singleCrossing positive))^[n]
      zeroTangle).Respects F ![lo 0, lo n, hi n, hi 0] ∧
    ((fun T : UnorientedVirtualTangleDiagram 4 => T.sum (singleCrossing positive))^[n]
      zeroTangle).numCrossings = n
  | 0, _ => ⟨respects_zeroTangle rfl rfl, rfl⟩
  | n + 1, hF => by
    obtain ⟨ih, hn⟩ := respects_band positive n fun k hk => hF k (hk.trans n.lt_succ_self)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, by show _ + 1 = _; rw [hn]⟩
    refine ih.sum (E' := ![lo n, lo (n + 1), hi (n + 1), hi n]) ?_ rfl rfl
    rw [hn]
    have := hF n n.lt_succ_self
    suffices H : ∀ z : (Fin 1 × Fin 4) ⊕ Fin 4,
        Sum.elim (fun x : Fin 1 × Fin 4 => F (n + x.1) x.2)
            ![lo n, lo (n + 1), hi (n + 1), hi n] ((singleCrossing positive).edge z) =
          Sum.elim (fun x : Fin 1 × Fin 4 => F (n + x.1) x.2)
            ![lo n, lo (n + 1), hi (n + 1), hi n] z from H
    have key : ∀ (p : Bool) (i : Fin 4),
        (i - if p then 1 else 0) + (if p then 1 else 0) = i := by decide
    rintro (⟨c, s⟩ | i)
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact (this s).symm
    · exact (this (i - if positive then 1 else 0)).trans (congrArg _ (key positive i))

/-- The letters of a band on the middle pair of positions when it is horizontal and on the left
pair otherwise. -/
def bandLetters (horizontal : Bool) (a : ℤ) : BraidWord 4 :=
  List.replicate a.natAbs
    (if horizontal then (1, !decide (0 < a)) else (0, decide (0 < a)))

/-- The letters of a rational tangle, the innermost crossing first. -/
def rationalPlatWord : Bool → List ℤ → BraidWord 4
  | _, [] => []
  | h, a :: l => rationalPlatWord (!h) l ++ bandLetters h a

/-- Whether the innermost arcs of a rational tangle are those of the tangle `∞`. -/
def rationalPlatBase : Bool → List ℤ → Bool
  | h, [] => h
  | h, _ :: l => rationalPlatBase (!h) l

/-- The letters of a rational tangle are on the first three positions. -/
theorem letter_ne_two : ∀ (h : Bool) (l : List ℤ), ∀ x ∈ rationalPlatWord h l, x.1 ≠ 2
  | _, [], _, hx => absurd hx (by simp [rationalPlatWord])
  | h, a :: l, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact letter_ne_two _ l x hx
    · rw [(List.mem_replicate.1 hx).2]
      cases h <;> simp

/-- Values of the four positions between the letters and of the slots of the crossings that are
constant along the threads. -/
def IsThreaded (f : ℕ → Fin 4 → α) (F : ℕ → Fin 4 → α) (L : BraidWord 4) : Prop :=
  ∀ (k : ℕ) (hk : k < L.length),
    (∀ p, p ≠ BraidGroup.left L[k].1 → p ≠ BraidGroup.right L[k].1 → f (k + 1) p = f k p) ∧
    ∀ s, F k s = ![f k (BraidGroup.right L[k].1), f (k + 1) (BraidGroup.right L[k].1),
      f (k + 1) (BraidGroup.left L[k].1), f k (BraidGroup.left L[k].1)]
        (s + if L[k].2 then 0 else 1)

/-- The values agree at the two ends of each innermost arc. -/
def IsBaseValue (nested : Bool) (e : Fin 4 → α) : Prop :=
  if nested then e 0 = e 3 ∧ e 1 = e 2 else e 0 = e 1 ∧ e 2 = e 3

theorem IsThreaded.append {f F : ℕ → Fin 4 → α} {L L' : BraidWord 4}
    (h : IsThreaded f F (L ++ L')) :
    IsThreaded f F L ∧
      IsThreaded (fun k => f (L.length + k)) (fun k => F (L.length + k)) L' := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  · have := h (L.length + k) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    simpa only [add_assoc] using this

theorem IsThreaded.replicate {f F : ℕ → Fin 4 → α} {i : Fin (4 - 1)} {o : Bool} {n : ℕ}
    (h : IsThreaded f F (List.replicate n (i, o) : BraidWord 4)) :
    (∀ k ≤ n, ∀ p, p ≠ BraidGroup.left i → p ≠ BraidGroup.right i → f k p = f 0 p) ∧
    ∀ k < n, ∀ s, F k s = ![f k (BraidGroup.right i), f (k + 1) (BraidGroup.right i),
      f (k + 1) (BraidGroup.left i), f k (BraidGroup.left i)] (s + if o then 0 else 1) := by
  refine ⟨fun k hk p hl hr => ?_, fun k hk s => ?_⟩
  · induction k with
    | zero => rfl
    | succ k ih =>
      have := h k (by simp; omega)
      simp only [List.getElem_replicate] at this
      rw [this.1 p hl hr, ih (Nat.le_of_succ_le hk)]
  · have := h k (by simpa using hk)
    simp only [List.getElem_replicate] at this
    exact this.2 s

/-- The values of a rational tangle from those of its levels. -/
theorem respects_rationalTangleAux : ∀ (h : Bool) (l : List ℤ) (f F : ℕ → Fin 4 → α),
    IsBaseValue (rationalPlatBase h l) (f 0) → IsThreaded f F (rationalPlatWord h l) →
    (rationalTangleAux h l).Respects F (fun i => f (rationalPlatWord h l).length i.rev) ∧
      (rationalTangleAux h l).numCrossings = (rationalPlatWord h l).length
  | true, [], f, F, hb, _ => ⟨respects_inftyTangle hb.1.symm hb.2.symm, rfl⟩
  | false, [], f, F, hb, _ => ⟨respects_zeroTangle hb.2.symm hb.1.symm, rfl⟩
  | true, a :: l, f, F, hb, hF => by
    obtain ⟨hF₁, hF₂⟩ := IsThreaded.append (L' := bandLetters true a) hF
    obtain ⟨hT, hn⟩ := respects_rationalTangleAux false l f F hb hF₁
    obtain ⟨hkeep, hval⟩ := hF₂.replicate
    set m := (rationalPlatWord false l).length
    have hB := respects_band (α := α) (F := fun k => F (m + k)) (decide (0 < a))
      (lo := fun k => f (m + k) 2) (hi := fun k => f (m + k) 1) a.natAbs fun k hk s => by
        refine (hval k hk s).trans (congrArg _ ?_)
        cases decide (0 < a) <;> rfl
    have hlen : (rationalPlatWord true (a :: l)).length = m + a.natAbs := by
      simp [rationalPlatWord, bandLetters, m]
    rw [hlen]
    refine ⟨?_, by show _ + _ = _; rw [hn]; exact congrArg _ hB.2⟩
    have hs := hT.sum (S := integerTangle a) (E' := _) (by rw [hn]; exact hB.1) rfl rfl
    refine cast (congrArg ((rationalTangleAux true (a :: l)).Respects F) ?_) hs
    funext i
    fin_cases i
    · exact (hkeep _ le_rfl 3 (by decide) (by decide)).symm
    · rfl
    · rfl
    · exact (hkeep _ le_rfl 0 (by decide) (by decide)).symm
  | false, a :: l, f, F, hb, hF => by
    obtain ⟨hF₁, hF₂⟩ := IsThreaded.append (L' := bandLetters false a) hF
    obtain ⟨hT, hn⟩ := respects_rationalTangleAux true l f F hb hF₁
    obtain ⟨hkeep, hval⟩ := hF₂.replicate
    set m := (rationalPlatWord true l).length
    have hB := respects_band (α := α) (F := fun k => F (m + k)) (decide (0 < -a))
      (lo := fun k => f (m + k) 1) (hi := fun k => f (m + k) 0) a.natAbs fun k hk s => by
        refine (hval k hk s).trans (congrArg _ (congrArg _ ?_))
        have : a ≠ 0 := by omega
        by_cases ha : 0 < a <;> simp [ha] <;> omega
    have hlen : (rationalPlatWord false (a :: l)).length = m + a.natAbs := by
      simp [rationalPlatWord, bandLetters, m]
    rw [hlen]
    refine ⟨?_, by
      show _ + (integerTangle (-a)).numCrossings = _
      rw [integerTangle, Int.natAbs_neg]
      exact congrArg₂ (· + ·) hn hB.2⟩
    have hB' : (integerTangle (-a)).Respects (fun k => F (m + k))
        ![f (m + 0) 1, f (m + a.natAbs) 1, f (m + a.natAbs) 0, f (m + 0) 0] := by
      rw [integerTangle, Int.natAbs_neg]
      exact hB.1
    have hs := (Respects.renumberEnds (T := rationalTangleAux true l) (Equiv.addRight (-1 : Fin 4))
      (E := fun i => f m (i + 1).rev) (by convert hT using 1; funext i; fin_cases i <;> rfl)).sum
      (by show Respects _ (fun k => F ((rationalTangleAux true l).numCrossings + k)) _
          rw [hn]; exact hB') rfl rfl
    refine Respects.renumberEnds _ (cast (congrArg (Respects _ F) ?_) hs)
    funext i
    fin_cases i
    · exact (hkeep _ le_rfl 2 (by decide) (by decide)).symm
    · rfl
    · rfl
    · exact (hkeep _ le_rfl 3 (by decide) (by decide)).symm

/-- Levels threaded through a plat give the two ends of every edge of the denominator closure one
value. -/
theorem apply_edge_denominatorClosure (l : List ℤ) (f F : ℕ → Fin 4 → α)
    (hb : IsBaseValue (rationalPlatBase true l) (f 0))
    (hF : IsThreaded f F (rationalPlatWord true l))
    (ht : IsBaseValue true (f (rationalPlatWord true l).length))
    (x : Fin (denominatorClosure (rationalTangle l)).numCrossings × Fin 4) :
    F ((denominatorClosure (rationalTangle l)).edge x).1
        ((denominatorClosure (rationalTangle l)).edge x).2 = F x.1 x.2 := by
  set e := f (rationalPlatWord true l).length
  set σ : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := by decide
      right_inv := by decide }
  have hT : (rationalTangle l).Respects F fun i => e i.rev :=
    (respects_rationalTangleAux true l f F hb hF).1
  have hr : ((rationalTangle l).renumberEnds σ).Respects F fun i => e (σ.symm i).rev :=
    .renumberEnds _ (by convert hT using 1; funext i; simp)
  exact ((hr.joinLastEnds (b := 2) ht.2.symm).joinLastEnds (b := 0)
    ht.1.symm).apply_edge_toUnorientedDiagram x

end Canon.UnorientedVirtualTangleDiagram
