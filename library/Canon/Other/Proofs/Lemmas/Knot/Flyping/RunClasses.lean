import Canon.Other.Proofs.Lemmas.Knot.Flyping.JumpPairing
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Excess

/-!
# Colours without switches and jumps are those of components

A colour without switches and without jumps extends over the curve of the leaf by the values of
its runs. It then has one value on each component of the old state and is zero on the link, so
the dimension of these colours is less than the number of components.

## Main results

* `Canon.Flyping.Leaf.finrank_ker_add_one_le`
-/

namespace Canon.Flyping.Leaf

open Module Relation Classical

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- The value of a colour at a point: that of its run at an event on the curve, zero at letters
and band points. -/
noncomputable def pointColour : L.colours →ₗ[ZMod 2] (S.Point → ZMod 2) :=
  LinearMap.pi fun a => match a with
    | .inl (.inl p) =>
      if L.Curve (.inl p) then L.itemColour (.inl p)
      else (LinearMap.proj p).comp ((LinearMap.fst _ _ _).comp L.colours.subtype)
    | _ => 0

variable {L}

/-- A colour without switches has one value at the two sides of an event. -/
theorem pointColour_eventFlip (g : L.colours) (v : S.Event) :
    L.pointColour g (.inl (.inl (.inr (S.eventFlip v)))) =
      L.pointColour g (.inl (.inl (.inr v))) := by
  suffices h : ∀ c j, L.pointColour g (.inl (.inl (.inr ⟨(c, false), j⟩))) =
      L.pointColour g (.inl (.inl (.inr ⟨(c, true), j⟩))) by
    obtain ⟨⟨c, _ | _⟩, j⟩ := v
    exacts [(h c j).symm, h c j]
  intro c j
  by_cases he : L.IsRunEnd c j
  · have hrun := L.runColour_of_isRunEnd g he
    have hnc := (L.not_onCurve_survivor he).1
    have hc := (L.not_onCurve_survivor he).2
    revert hrun hnc hc
    generalize L.survivor c j = b
    cases b <;> intro hrun hnc hc
    · change L.Curve (.inl (.inr ⟨(c, true), j⟩)) at hc
      simp_all [pointColour, itemColour, OnCurve]
    · change L.Curve (.inl (.inr ⟨(c, false), j⟩)) at hc
      simp_all [pointColour, itemColour, OnCurve]
  · by_cases hc : L.OnCurve (c, false) j
    · have ht : L.OnCurve (c, true) j := (not_not.1 he).1 hc
      simp_all [pointColour, itemColour, OnCurve]
    · have ht : ¬ L.OnCurve (c, true) j := fun ht => hc ((not_not.1 he).2 ht)
      have := CharTwo.add_eq_zero.1 (L.colour_add_of_not_isRunEnd g he)
      simp_all [pointColour, OnCurve]

/-- A colour without switches and jumps has one value along each arc and is zero at the points of
the link. -/
theorem pointColour_step (g : L.colours) (hs : L.switch g = 0) (hd : L.colourJump g = 0) :
    (∀ a b, S.AnyStep a b → L.pointColour g a = L.pointColour g b) ∧
      ∀ a, S.IsBoundaryPoint a → L.pointColour g a = 0 := by
  obtain ⟨hsw, hletter⟩ := colour_switch hs
  obtain ⟨h₁, h₂, -, -, -, -, -, -⟩ := g.2
  have hzero : ∀ a, S.IsBoundaryPoint a → L.pointColour g a = 0 := by
    rintro (((e | v) | l) | k) ha
    · by_cases hc : L.Curve (.inl (.inl e))
      · simp [pointColour, itemColour, hc]
      · simp [pointColour, hc, colour_endpoint g e]
    · exact ha.elim
    · rfl
    · rfl
  have hface : ∀ p, L.pointColour g (.inl (.inl (S.faceMate p))) =
      L.pointColour g (.inl (.inl p)) := fun p => by
    have hiff : L.Curve (.inl p) ↔ L.Curve (.inl (S.faceMate p)) :=
      L.curve_step _ _ (.inl ⟨p, rfl, rfl⟩)
    by_cases hc : L.Curve (.inl p)
    · have := congrFun hd (.inl p)
      simp [colourJump, hc] at this
      simpa [pointColour, hc, hiff.1 hc] using (CharTwo.add_eq_zero.1 this).symm
    · simp [pointColour, hc, mt hiff.2 hc, (h₁ p).1]
  have htop : ∀ q, L.pointColour g (.inl (S.holeTop q)) =
      if L.Curve (S.holeTop q) then L.itemColour (.inr q) g else g.1.2 q := by
    rintro (l | v)
    · simp [pointColour, itemColour, Marks.holeTop, hletter l]
    · simp only [hsw v]
      simp [pointColour, itemColour, Marks.holeTop]
      by_cases hc : L.Curve (.inl (.inr v)) <;> simp [hc]
  have hhole : ∀ q, L.pointColour g (.inl (S.holeTop (S.holeMate q))) =
      L.pointColour g (.inl (S.holeTop q)) := fun q => by
    have hiff : L.Curve (S.holeTop q) ↔ L.Curve (S.holeTop (S.holeMate q)) :=
      L.curve_step _ _ (.inr (.inr ⟨q, rfl, rfl⟩))
    rw [htop, htop]
    by_cases hc : L.Curve (S.holeTop q)
    · have := congrFun hd (.inr q)
      simp [colourJump, hc] at this
      simpa [hc, hiff.1 hc] using (CharTwo.add_eq_zero.1 this).symm
    · simp [hc, mt hiff.2 hc, (h₂ q).1]
  have hbottom : ∀ q, L.pointColour g (.inl (S.holeBottom q)) =
      L.pointColour g (.inl (S.holeTop q)) := by
    rintro (l | v)
    exacts [rfl, pointColour_eventFlip g v]
  have hlist : ∀ e i, S.IsBoundaryPoint (S.listPoint e i) := fun e i => by
    simp only [Marks.listPoint]
    split_ifs <;> trivial
  have hlast : ∀ e, S.IsBoundaryPoint (S.lastPoint e) := fun e => by
    by_cases h0 : S.listLength e = 0
    · rw [Marks.lastPoint, dif_pos h0]
      trivial
    · rw [Marks.lastPoint, dif_neg h0]
      exact hlist _ _
  refine ⟨?_, hzero⟩
  rintro a b ((⟨p, rfl, rfl⟩ | hl | ⟨q, rfl, rfl⟩) | (⟨p, rfl, rfl⟩ | hl | ⟨q, rfl, rfl⟩) |
    ⟨v, rfl, rfl⟩)
  · exact (hface p).symm
  · rcases hl with ⟨l, hl⟩ | ⟨c, hc⟩
    · rw [hzero (.inl (.inr l)) trivial, hzero _ (hlist _ _)]
    · rw [hzero _ (S.isBoundaryPoint_firstPoint _), hzero _ (S.isBoundaryPoint_firstPoint _)]
  · exact (hhole q).symm
  · exact (hface p).symm
  · rcases hl with ⟨l, hl⟩ | ⟨c, hc⟩ | ⟨k, hk⟩
    · rw [hzero (.inl (.inr l)) trivial, hzero _ (hlist _ _)]
    · rw [hzero _ (hlast _), hzero _ (hlast _)]
    · rw [hzero _ (hlast _), hzero (.inr _) trivial]
  · rw [hbottom, hbottom, hhole]
  · exact (pointColour_eventFlip g v).symm

variable (L) [Fintype C]

/-- **Colours without switches and jumps** are one fewer in dimension than the components. -/
theorem finrank_ker_add_one_le (hF : F.IsSpherical) :
    finrank (ZMod 2) ↥(LinearMap.ker L.switch ⊓ LinearMap.ker L.colourJump) + 1 ≤
      classCount fun a b => S.AnyStep a b ∨ S.ReachesLink a ∧ S.ReachesLink b := by
  let rC : S.Point → S.Point → Prop := fun a b =>
    S.AnyStep a b ∨ S.ReachesLink a ∧ S.ReachesLink b
  let Q := Quotient (EqvGen.setoid rC)
  let := Fintype.ofFinite Q
  obtain ⟨k⟩ := hF.nonempty
  let link : Q := Quotient.mk _ (S.firstPoint k)
  let M := LinearMap.ker L.switch ⊓ LinearMap.ker L.colourJump
  let Φ : M →ₗ[ZMod 2] ({c : Q // c ≠ link} → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (fun c : {c : Q // c ≠ link} => c.1.out) ∘ₗ
      L.pointColour ∘ₗ M.subtype
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, hs, hd⟩ hg
    obtain ⟨hstep, hzero⟩ := pointColour_step g hs hd
    have hreach : ∀ a, S.ReachesLink a → L.pointColour g a = 0 := fun a ⟨b, hb, hab⟩ =>
      (Setoid.eqvGen_le (s := Setoid.ker (L.pointColour g)) hstep hab).trans (hzero b hb)
    have hcl : ∀ {a b}, (Quotient.mk _ a : Q) = Quotient.mk _ b →
        L.pointColour g a = L.pointColour g b := fun h =>
      Setoid.eqvGen_le (s := Setoid.ker (L.pointColour g)) (fun a b h => by
        rcases h with h | ⟨ha, hb⟩
        exacts [hstep a b h, (hreach a ha).trans (hreach b hb).symm]) (Quotient.exact h)
    have hall : ∀ a, L.pointColour g a = 0 := fun a => by
      by_cases hc : (Quotient.mk _ a : Q) = link
      · exact (hcl hc).trans (hzero _ (S.isBoundaryPoint_firstPoint k))
      · exact (hcl (Quotient.out_eq (Quotient.mk _ a)).symm).trans (congrFun hg ⟨_, hc⟩)
    obtain ⟨hsw, hletter⟩ := colour_switch hs
    have h₁ : ∀ p, g.1.1 p = 0 := fun p => by
      by_cases hc : L.Curve (.inl p)
      · exact g.2.2.2.1 p hc
      · simpa [pointColour, hc] using hall (.inl (.inl p))
    refine Subtype.ext (Subtype.ext (Prod.ext (funext h₁) (funext ?_)))
    rintro (l | v)
    exacts [hletter l, (hsw v).trans (h₁ _)]
  have h := LinearMap.finrank_le_finrank_of_injective hΦ
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at h
  have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.2 ⟨link⟩
  have hQ : classCount rC = Fintype.card Q := Nat.card_eq_fintype_card
  change finrank (ZMod 2) M + 1 ≤ classCount rC
  omega

end Canon.Flyping.Leaf
