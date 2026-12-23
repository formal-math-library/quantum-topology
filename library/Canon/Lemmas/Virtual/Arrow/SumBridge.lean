/-
The state sum of a virtual link diagram on the darts of its code and on its classical signed code.
-/
import Canon.Virtual.LinkDiagram
import Canon.Lemmas.Virtual.Arrow.CodeSum
import Canon.Lemmas.Virtual.Arrow.SmoothSplice
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Reidemeister.GaussOfPD

/-!
# From the darts of a picture to the classical signed code

A state of a virtual link diagram chooses a smoothing at every classical crossing.  Its loops run
on the darts of the picture, straight through the virtual crossings.  The classical signed code is
the code of the picture with the virtual crossings removed, and its states choose at each crossing
the smoothing along (`1`) or against (`-1`) the directions.  Corresponding states have the same
loop sums, up to the components that meet virtual crossings only, and the same exponent of `A`.

## Main results

* `Virtual.Arrow.loopSums_smooth_eq_code`: the loop sums of corresponding states.
* `Virtual.Arrow.sum_smooth_eq_codeSum`: the state sum of the diagram is that of its classical
  code.
-/

open Diagram Reidemeister Finset

namespace Virtual.Arrow

variable {P : PD} (o : P.Orientation)

/-- Opposite darts lie on one passage. -/
theorem pdPassage_opp_eq (d : P.Dart) : pdPassage P (P.opp d) = pdPassage P d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (w : Bool) (j : ZMod 4), (decide (j + 2 = 1 ∨ j + 2 = 3) == w) =
      (decide (j = 1 ∨ j = 3) == w) := by decide
  exact Prod.ext rfl (((P.isOver_eq c (i + 2)).trans (key _ i)).trans (P.isOver_eq c i).symm)

/-- The passage of a dart and whether the strand leaves the crossing along it. -/
def dartPassageSide : P.Dart ≃ (P.Crossing × Bool) × Bool where
  toFun d := (pdPassage P d, o.out d)
  invFun z := if z.2 then pdOutDart P o z.1 else pdInDart P o z.1
  left_inv d := by
    cases h : o.out d
    · simpa [h] using pdInDart_pdPassage P o d h
    · simpa [h] using pdOutDart_pdPassage P o d h
  right_inv z := by
    obtain ⟨q, b⟩ := z
    cases b
    · simp [pdPassage_pdInDart, out_pdInDart]
    · simp [pdPassage_pdOutDart, out_pdOutDart]

/-- The arcs of the picture are the arcs between consecutive passages. -/
theorem passageArcs_dartPassageSide (d : P.Dart) :
    passageArcs (gaussOfPD P o).nxt (dartPassageSide o d) =
      dartPassageSide o (P.edgePerm d) := by
  show passageArcs (gaussOfPD P o).nxt (pdPassage P d, o.out d) =
    (pdPassage P (P.edge d), o.out (P.edge d))
  cases h : o.out d
  · rw [passageArcs_false, gaussOfPD_nxt_symm_pdPassage P o d h, o.out_edge, h]
    rfl
  · rw [passageArcs_true, gaussOfPD_nxt_pdPassage P o d h, o.out_edge, h]
    rfl

/-- The sign of a crossing of the picture as a unit. -/
theorem codeSign_gaussOfPD (c : P.Crossing) :
    ((codeSign (gaussOfPD P o) c : ℤˣ) : ℤ) = P.sign o c := by
  unfold codeSign PD.sign
  rw [gaussOfPD_sgn]
  split <;> rfl

variable (X : Virtual.LinkDiagram) (o : X.code.Orientation)

/-- The state on the classical signed code of a state of the diagram: the smoothing along the
directions is the `A`-smoothing at a positive crossing. -/
def passageState (G₀ : GaussCode X.ClassicalCrossing) (s : X.State) :
    X.ClassicalCrossing → ℤˣ :=
  fun c => if s c then -codeSign G₀ c else codeSign G₀ c

/-- The exponent of `A` of corresponding states. -/
theorem codeExponent_passageState (G₀ : GaussCode X.ClassicalCrossing) (s : X.State) :
    codeExponent G₀ (passageState X G₀ s) =
      ((univ.filter fun c => s c = false).card : ℤ) -
        (univ.filter fun c => s c = true).card := by
  have h1 : ∀ c, ((passageState X G₀ s c : ℤˣ) : ℤ) * ((codeSign G₀ c : ℤˣ) : ℤ) =
      (if s c = false then 1 else 0) - (if s c = true then 1 else 0) := by
    intro c
    rcases Int.units_eq_one_or (codeSign G₀ c) with h | h <;> cases hs : s c <;>
      simp [passageState, h, hs]
  rw [codeExponent, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole]

/-- The states of the diagram and those of its classical signed code. -/
def passageStateEquiv (G₀ : GaussCode X.ClassicalCrossing) :
    X.State ≃ (X.ClassicalCrossing → ℤˣ) where
  toFun := passageState X G₀
  invFun t c := decide (t c ≠ codeSign G₀ c)
  left_inv s := by
    funext c
    rcases Int.units_eq_one_or (codeSign G₀ c) with h | h <;> cases hs : s c <;>
      simp [passageState, h, hs]
  right_inv t := by
    funext c
    rcases Int.units_eq_one_or (codeSign G₀ c) with h | h <;>
      rcases Int.units_eq_one_or (t c) with h' | h' <;> simp [passageState, h, h']

variable {G₀ : GaussCode X.ClassicalCrossing} {cs : List X.code.Crossing}

/-- At a classical crossing the smoothing of a state is the splice of the corresponding state of
the classical code, with the same cusps. -/
theorem smooth_eq_codeSplice
    (hG : G₀.Embeds ((gaussOfPD X.code o).killList cs) Subtype.val) (s : X.State)
    (c : X.ClassicalCrossing) (d : X.code.Dart) (hd : d.1 = c.1) :
    dartPassageSide o (X.smoothPerm s d) =
        Prod.map (Prod.map Subtype.val id) id
          (codeSplice (passageState X G₀ s) ((c, X.code.isOver d), o.out d)) ∧
      smoothWeight X.code o (X.smoothPerm s) d =
        codeWeight G₀ (passageState X G₀ s) ((c, X.code.isOver d), o.out d) := by
  obtain ⟨c', i⟩ := d
  obtain ⟨c, hc⟩ := c
  simp only at hd
  subst hd
  have hsign : codeSign G₀ ⟨c', hc⟩ = codeSign (gaussOfPD X.code o) c' := by
    rw [codeSign, codeSign, ← hG.2.2.1, GaussCode.killList_sgn]
  have hsm : X.smoothPerm s (c', i) = X.code.smooth (fun _ => s ⟨c', hc⟩) (c', i) := dif_pos hc
  have hout := X.code.out_smooth o c' (s ⟨c', hc⟩) i
  have hfst : (X.code.smooth (fun _ => s ⟨c', hc⟩) (c', i)).1 = c' := X.code.smooth_fst _ _
  have hover : X.code.isOver (X.code.smooth (fun _ => s ⟨c', hc⟩) (c', i)) =
      !X.code.isOver (c', i) := by
    unfold PD.smooth
    split_ifs
    · exact X.code.isOver_rot c' i
    · exact X.code.isOver_sub_one c' i
  have hw : smoothWeight X.code o (X.smoothPerm s) (c', i) =
      if o.out (X.code.smooth (fun _ => s ⟨c', hc⟩) (c', i)) = o.out (c', i) then
        cuspWeight X.code o (c', i) else 0 := by
    rw [smoothWeight, hsm]
  rw [hw, hsm]
  have hcusp : cuspWeight X.code o (c', i) = (codeSign G₀ ⟨c', hc⟩ : ℤ) *
      ((if X.code.isOver (c', i) then 1 else -1) * (if o.out (c', i) then -1 else 1)) := by
    rw [cuspWeight, hsign, codeSign_gaussOfPD]
    cases X.code.isOver (c', i) <;> cases o.out (c', i) <;> rfl
  rw [hcusp, hout]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  constructor
  · refine Prod.ext (Prod.ext hfst hover) ?_
    show o.out (X.code.smooth (fun _ => s ⟨c', hc⟩) (c', i)) =
      if passageState X G₀ s ⟨c', hc⟩ = 1 then !o.out (c', i) else o.out (c', i)
    rw [hout, passageState, hsign, codeSign, gaussOfPD_sgn]
    cases ((o.out (c', 0) == o.out (c', 1)) != X.code.oddOver c') <;> cases s ⟨c', hc⟩ <;>
      cases o.out (c', i) <;> simp [hne]
  · rw [codeWeight]
    simp only [passageState]
    rw [hsign, codeSign, gaussOfPD_sgn]
    cases ((o.out (c', 0) == o.out (c', 1)) != X.code.oddOver c') <;> cases s ⟨c', hc⟩ <;>
      cases o.out (c', i) <;> cases X.code.isOver (c', i) <;> simp [hne]

/-- **Corresponding states have the same loops.**  The loop sums on the darts of the picture are
those of the classical code, and one weightless loop for each component that the removal of the
virtual crossings leaves without crossings. -/
theorem loopSums_smooth_eq_code (hnd : cs.Nodup) (hcs : ∀ c, c ∈ cs ↔ X.isVirtual c = true)
    (hG : G₀.Embeds ((gaussOfPD X.code o).killList cs) Subtype.val) (s : X.State) :
    ∃ k : ℕ, G₀.loops = X.code.loops + k ∧
      loopSums X.code.edgePerm (X.smoothPerm s) (smoothWeight X.code o (X.smoothPerm s)) =
        loopSums (passageArcs G₀.nxt) (codeSplice (passageState X G₀ s))
          (codeWeight G₀ (passageState X G₀ s)) + Multiset.replicate (2 * k) 0 := by
  set E := dartPassageSide o with hE
  set δ := E.permCongr (X.smoothPerm s) with hδ
  set w : (X.code.Crossing × Bool) × Bool → ℤ :=
    smoothWeight X.code o (X.smoothPerm s) ∘ E.symm with hw
  refine ⟨skipCount (gaussOfPD X.code o).nxt (GaussCode.passagesOf cs), ?_, ?_⟩
  · rw [hG.2.2.2, GaussCode.killList_loops]
    rfl
  have hmem : ∀ q : X.code.Crossing × Bool, q ∈ GaussCode.passagesOf cs ↔ q.1 ∈ cs := by
    rintro ⟨c, b⟩
    cases b <;> simp [GaussCode.passagesOf]
  have hndp : (GaussCode.passagesOf cs).Nodup := by
    unfold GaussCode.passagesOf
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp, hnd.imp fun {a b} hab => ?_⟩
    simp [Function.onFun, Ne.symm hab]
  have hfst : ∀ z, (E.symm z).1 = z.1.1 := fun z => by
    have := congrArg (fun x => x.1.1) (E.apply_symm_apply z)
    exact this
  have hvirt : ∀ z : (X.code.Crossing × Bool) × Bool, z.1.1 ∈ cs →
      δ z = (z.1, !z.2) ∧ w z = 0 := by
    intro z hz
    have hv : X.isVirtual (E.symm z).1 = true := by rw [hfst]; exact (hcs _).1 hz
    have e : X.smoothPerm s (E.symm z) = X.code.opp (E.symm z) :=
      dif_neg (by rw [hv]; exact Bool.noConfusion)
    have hpass : (pdPassage X.code (E.symm z), o.out (E.symm z)) = z := E.apply_symm_apply z
    constructor
    · show E (X.smoothPerm s (E.symm z)) = _
      rw [e]
      show (pdPassage X.code (X.code.opp (E.symm z)), o.out (X.code.opp (E.symm z))) = _
      rw [pdPassage_opp_eq, o.out_opp]
      conv_rhs => rw [← hpass]
    · show smoothWeight X.code o (X.smoothPerm s) (E.symm z) = 0
      rw [smoothWeight, e, o.out_opp, if_neg]
      exact Bool.not_ne_self _
  have key := loopSums_of_straight (σ := (gaussOfPD X.code o).nxt) (σ₀ := G₀.nxt)
    (R := GaussCode.passagesOf cs)
    (ι := fun q : X.ClassicalCrossing × Bool => (q.1.1, q.2)) hndp
    (fun a b h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :))
    (fun q => by
      rw [hmem, hcs]
      constructor
      · intro h x hx
        have h2 := x.1.2
        rw [show x.1.1 = q.1 from congrArg Prod.fst hx, h] at h2
        exact Bool.noConfusion h2
      · intro h
        by_contra hne
        exact h (⟨q.1, by simpa using hne⟩, q.2) rfl)
    (fun x => by rw [← GaussCode.killList_nxt]; exact hG.2.1 x)
    (δ := δ) (w := w) (δ₀ := codeSplice (passageState X G₀ s))
    (w₀ := codeWeight G₀ (passageState X G₀ s))
    (fun z => by
      show E (X.smoothPerm s (E.symm (E (X.smoothPerm s (E.symm z))))) = z
      rw [E.symm_apply_apply]
      show E (X.smooth s (X.smooth s (E.symm z))) = z
      rw [X.smooth_involutive, E.apply_symm_apply])
    (fun q hq => (hvirt (q, false) ((hmem q).1 hq)).1)
    (fun q hq b => (hvirt (q, b) ((hmem q).1 hq)).2)
    (fun z => by
      obtain ⟨⟨c, b⟩, b'⟩ := z
      have hd := E.apply_symm_apply ((c.1, b), b')
      have h := (smooth_eq_codeSplice X o hG s c (E.symm ((c.1, b), b')) (hfst _)).1
      rw [show X.code.isOver (E.symm ((c.1, b), b')) = b from congrArg (fun x => x.1.2) hd,
        show o.out (E.symm ((c.1, b), b')) = b' from congrArg Prod.snd hd] at h
      exact h)
    (fun z => by
      obtain ⟨⟨c, b⟩, b'⟩ := z
      have hd := E.apply_symm_apply ((c.1, b), b')
      have h := (smooth_eq_codeSplice X o hG s c (E.symm ((c.1, b), b')) (hfst _)).2
      rw [show X.code.isOver (E.symm ((c.1, b), b')) = b from congrArg (fun x => x.1.2) hd,
        show o.out (E.symm ((c.1, b), b')) = b' from congrArg Prod.snd hd] at h
      exact h)
  rw [← key, loopSums_of_equiv E (fun d => passageArcs_dartPassageSide o d)
    (δ' := X.smoothPerm s) fun d => by
      show E (X.smoothPerm s (E.symm (E d))) = _
      rw [E.symm_apply_apply]]
  congr 1
  funext d
  simp [hw]

variable {R : Type*} [CommRing R]

/-- **The state sum of a diagram is that of its classical code.** -/
theorem sum_smooth_eq_codeSum (hnd : cs.Nodup) (hcs : ∀ c, c ∈ cs ↔ X.isVirtual c = true)
    (hG : G₀.Embeds ((gaussOfPD X.code o).killList cs) Subtype.val) (u : Rˣ) (f : ℕ → R) :
    ∑ s : X.State,
        ((u ^ (((univ.filter fun c => s c = false).card : ℤ) -
          (univ.filter fun c => s c = true).card) : Rˣ) : R) *
        (f 0 ^ X.code.loops * loopProduct f (loopSums X.code.edgePerm (X.smoothPerm s)
          (smoothWeight X.code o (X.smoothPerm s)))) = codeSum u f G₀ := by
  unfold codeSum
  rw [← (passageStateEquiv X G₀).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk, hsums⟩ := loopSums_smooth_eq_code X o hnd hcs hG s
  rw [hsums, loopProduct_add_replicate, codeValue, hk, pow_add]
  show _ = ((u ^ codeExponent G₀ (passageState X G₀ s) : Rˣ) : R) * _
  rw [codeExponent_passageState]
  show _ = _ * (f 0 ^ X.code.loops * f 0 ^ k *
    loopProduct f (loopSums (passageArcs G₀.nxt) (codeSplice (passageState X G₀ s))
      (codeWeight G₀ (passageState X G₀ s))))
  ring

/-- The writhe of the classical code is the sum of the signs of the classical crossings. -/
theorem codeWrithe_eq_sum_sign
    (hG : G₀.Embeds ((gaussOfPD X.code o).killList cs) Subtype.val) :
    codeWrithe G₀ = ∑ c : X.ClassicalCrossing, X.code.sign o c.1 := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← codeSign_gaussOfPD, codeSign, codeSign, ← hG.2.2.1, GaussCode.killList_sgn]

end Virtual.Arrow
