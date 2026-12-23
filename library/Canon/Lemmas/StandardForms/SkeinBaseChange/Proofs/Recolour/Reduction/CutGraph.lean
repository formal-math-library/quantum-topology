/-
The graph of the pieces of ribbons cut at their middles.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.Boxes

/-!
# Ribbons cut at their middles

A ribbon that is no annulus leaves two pieces when its middle is taken out, one at each of its
ends, and an annulus leaves one. A piece is run through by an increasing parameter that has
speed `1` near the coupons and the speed of the axis of the box near the boxes.

## Main definitions

* `StandardForms.SkeinBaseChange.cutGraph`: the graph of the pieces.
* `StandardForms.SkeinBaseChange.cutBase`, `midBase`: its bases at coupons and at the boxes.
* `StandardForms.SkeinBaseChange.pieceParam`: the parameters of the pieces.

## Main results

* `StandardForms.SkeinBaseChange.isFree_cutGraph_iff`: the free bases are those at the boxes.
* `StandardForms.SkeinBaseChange.exists_cutPoint`: the point of the ribbon under a point of a
  piece.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable (Γ : RibbonGraphB)

/-- The pieces: one for every ribbon, and a second one for a ribbon that is no annulus. -/
abbrev CutPiece : Type :=
  Fin Γ.ribbons ⊕ {r // Γ.annular r = false}

/-- The piece at the end `e` of a ribbon. -/
def endPiece (r : Fin Γ.ribbons) (e : Bool) : CutPiece Γ :=
  if h : e = true ∧ Γ.annular r = false then .inr ⟨r, h.2⟩ else .inl r

/-- The ribbon of a piece. -/
def pieceRibbon : CutPiece Γ → Fin Γ.ribbons :=
  Sum.elim id Subtype.val

/-- The piece at an end lies on its ribbon. -/
theorem pieceRibbon_endPiece (r : Fin Γ.ribbons) (e : Bool) :
    pieceRibbon Γ (endPiece Γ r e) = r := by
  rw [endPiece]
  split <;> rfl

/-- Every piece is the piece at an end of its ribbon. -/
theorem endPiece_pieceRibbon (q : CutPiece Γ) :
    endPiece Γ (pieceRibbon Γ q) q.isRight = q := by
  rcases q with r | ⟨r, hr⟩
  · rw [endPiece, dif_neg (by simp)]
    rfl
  · rw [endPiece, dif_pos ⟨rfl, hr⟩]
    rfl

/-- The pieces at the two ends of an annulus are one piece. -/
theorem endPiece_of_annular {r : Fin Γ.ribbons} (h : Γ.annular r = true) (e : Bool) :
    endPiece Γ r e = .inl r := by
  rw [endPiece, dif_neg (by simp [h])]

/-- The piece at the first end of a ribbon. -/
theorem endPiece_false (r : Fin Γ.ribbons) : endPiece Γ r false = .inl r := by
  rw [endPiece, dif_neg (by simp)]

/-- The piece at the second end of a ribbon that is no annulus. -/
theorem endPiece_true {r : Fin Γ.ribbons} (h : Γ.annular r = false) :
    endPiece Γ r true = .inr ⟨r, h⟩ := by
  rw [endPiece, dif_pos ⟨rfl, h⟩]

/-- Pieces at different ends of one ribbon are one piece only for an annulus. -/
theorem annular_of_endPiece_eq {r : Fin Γ.ribbons} {e : Bool}
    (h : endPiece Γ r (!e) = endPiece Γ r e) : Γ.annular r = true := by
  by_contra ha
  cases e <;> simp [endPiece, Bool.not_eq_true _ ▸ ha] at h

/-- The number of a piece. -/
def pieceIndex (q : CutPiece Γ) : Fin (Fintype.card (CutPiece Γ)) :=
  Fintype.equivFin _ q

/-- The piece with a number. -/
def pieceAt (i : Fin (Fintype.card (CutPiece Γ))) : CutPiece Γ :=
  (Fintype.equivFin _).symm i

/-- Numbering the pieces and reading the numbers are inverse. -/
theorem pieceAt_pieceIndex (q : CutPiece Γ) : pieceAt Γ (pieceIndex Γ q) = q :=
  Equiv.symm_apply_apply _ q

/-- Numbering the pieces and reading the numbers are inverse. -/
theorem pieceIndex_pieceAt (i : Fin (Fintype.card (CutPiece Γ))) :
    pieceIndex Γ (pieceAt Γ i) = i :=
  Equiv.apply_symm_apply _ i

/-- The base of a piece at a base of a ribbon. -/
def cutBase (b : Fin Γ.ribbons × Bool) : Fin (Fintype.card (CutPiece Γ)) × Bool :=
  (pieceIndex Γ (endPiece Γ b.1 b.2), b.2)

/-- The base of a piece at the middle of a ribbon, reached with the end `b.2`. -/
def midBase (b : Fin Γ.ribbons × Bool) : Fin (Fintype.card (CutPiece Γ)) × Bool :=
  (pieceIndex Γ (endPiece Γ b.1 (!b.2)), b.2)

/-- The ribbon of the base of a piece. -/
theorem pieceRibbon_cutBase (b : Fin Γ.ribbons × Bool) :
    pieceRibbon Γ (pieceAt Γ (cutBase Γ b).1) = b.1 := by
  rw [cutBase, pieceAt_pieceIndex, pieceRibbon_endPiece]

/-- The ribbon of the base of a piece at a middle. -/
theorem pieceRibbon_midBase (b : Fin Γ.ribbons × Bool) :
    pieceRibbon Γ (pieceAt Γ (midBase Γ b).1) = b.1 := by
  rw [midBase, pieceAt_pieceIndex, pieceRibbon_endPiece]

/-- The bases at the coupons of the pieces are different for different bases. -/
theorem cutBase_injective : Function.Injective (cutBase Γ) := fun b b' h =>
  Prod.ext (by rw [← pieceRibbon_cutBase Γ b, h, pieceRibbon_cutBase])
    (congrArg Prod.snd h :)

/-- The graph of the pieces: no annulus, the coupons and their legs as before. -/
@[simps coupons]
def cutGraph : RibbonGraphB where
  ribbons := Fintype.card (CutPiece Γ)
  coupons := Γ.coupons
  dir i := Γ.dir (pieceRibbon Γ (pieceAt Γ i))
  annular _ := false
  legs c top := (Γ.legs c top).map (cutBase Γ)
  legs_nodup c top := (Γ.legs_nodup c top).map (cutBase_injective Γ)
  legs_disjoint c top c' top' hne := by
    intro z hz hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', he⟩ := List.mem_map.1 hz'
    exact Γ.legs_disjoint c top c' top' hne hb (cutBase_injective Γ he ▸ hb')
  annular_not_leg _ _ _ _ h := by simp at h

/-- A piece points at its ends as its ribbon. -/
theorem upward_cutBase (b : Fin Γ.ribbons × Bool) (below : Bool) :
    (cutGraph Γ).upward (cutBase Γ b) below = Γ.upward b below :=
  congrArg (fun r => ((b.2 == Γ.dir r) == below)) (pieceRibbon_cutBase Γ b)

/-- A piece points at its middle end as its ribbon. -/
theorem upward_midBase (b : Fin Γ.ribbons × Bool) (below : Bool) :
    (cutGraph Γ).upward (midBase Γ b) below = Γ.upward b below :=
  congrArg (fun r => ((b.2 == Γ.dir r) == below)) (pieceRibbon_midBase Γ b)

/-- The free bases of the pieces of a graph without free bases are those at the middles. -/
theorem isFree_cutGraph_iff (hΓ : ∀ b, ¬Γ.IsFree b)
    (z : Fin (Fintype.card (CutPiece Γ)) × Bool) :
    (cutGraph Γ).IsFree z ↔ ∃ b, z = midBase Γ b := by
  constructor
  · rintro ⟨-, hz⟩
    obtain ⟨i, e⟩ := z
    set r := pieceRibbon Γ (pieceAt Γ i) with hr
    refine ⟨(r, e), ?_⟩
    by_contra hne
    have hq : endPiece Γ r e = pieceAt Γ i := by
      have h := endPiece_pieceRibbon Γ (pieceAt Γ i)
      rw [← hr] at h
      by_cases he : (pieceAt Γ i).isRight = e
      · rwa [he] at h
      · exfalso
        rw [Bool.eq_not.2 he] at h
        exact hne (by rw [midBase, h, pieceIndex_pieceAt])
    have han : Γ.annular r = false := by
      refine Bool.eq_false_iff.2 fun han => hne ?_
      rw [midBase, endPiece_of_annular Γ han, ← endPiece_of_annular Γ han e, hq,
        pieceIndex_pieceAt]
    obtain ⟨c, top, hleg⟩ : ∃ c top, (r, e) ∈ Γ.legs c top := by
      by_contra hc
      push Not at hc
      exact hΓ (r, e) ⟨han, hc⟩
    refine hz c top (List.mem_map.2 ⟨(r, e), hleg, ?_⟩)
    rw [cutBase, hq, pieceIndex_pieceAt]
  · rintro ⟨b, rfl⟩
    refine ⟨rfl, fun c top h => ?_⟩
    obtain ⟨b', hb', he⟩ := List.mem_map.1 h
    obtain rfl : b' = b := Prod.ext
      (by rw [← pieceRibbon_cutBase Γ b', he, pieceRibbon_midBase]) (congrArg Prod.snd he :)
    have hann : Γ.annular b'.1 = true :=
      annular_of_endPiece_eq Γ (by
        simpa [cutBase, midBase, pieceIndex] using (congrArg Prod.fst he).symm)
    exact Γ.annular_not_leg b'.1 b'.2 c top hann hb'

/-! ### The parameters of the pieces -/

variable {Γ}

/-- The value and the speed of the parameter of a piece at one of its ends, for boxes of length
`η`. -/
def pieceEnd (Γ : RibbonGraphB) (η : ℝ) : CutPiece Γ → Bool → ℝ × ℝ
  | .inl r, false => if Γ.annular r then (1 / 2 + η / 2, η) else (0, 1)
  | .inl r, true => if Γ.annular r then (3 / 2 - η / 2, η) else (1 / 2 - η / 2, η)
  | .inr _, false => (1 / 2 + η / 2, η)
  | .inr _, true => (1, 1)

/-- Parameters of the pieces exist: increasing, affine of the given speed near both ends. -/
theorem exists_pieceParam (q : CutPiece Γ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧
      ∀ e, h =ᶠ[𝓝 (level e)] fun t =>
        (pieceEnd Γ η q e).1 + (pieceEnd Γ η q e).2 * (t - level e) := by
  have hpos : ∀ e, 0 < (pieceEnd Γ η q e).2 := fun e => by
    rcases q with r | r <;> cases e <;> simp only [pieceEnd] <;>
      first | (split <;> simp [hη]) | simp [hη]
  obtain ⟨h, h1, h2, h3, h4⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := (1 / 4 : ℝ)) (b := 3 / 4) (α₀ := (pieceEnd Γ η q false).2)
    (β₀ := (pieceEnd Γ η q false).1) (α₁ := (pieceEnd Γ η q true).2)
    (β₁ := (pieceEnd Γ η q true).1 - (pieceEnd Γ η q true).2) (by norm_num) (hpos false)
    (hpos true) (by
      rcases q with r | r <;> simp only [pieceEnd] <;>
        first | (split <;> simp only <;> linarith) | linarith)
  refine ⟨h, h1, h2, fun e => ?_⟩
  cases e
  · filter_upwards [Iic_mem_nhds (show level false < 1 / 4 by norm_num [level])] with t ht
    rw [h3 t ht]
    simp [level]
    ring
  · filter_upwards [Ici_mem_nhds (show 3 / 4 < level true by norm_num [level])] with t ht
    rw [h4 t ht]
    simp [level]
    ring

/-- The parameter of a piece. -/
def pieceParam (q : CutPiece Γ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) : ℝ → ℝ :=
  (exists_pieceParam q hη hη').choose

section Param

variable (q : CutPiece Γ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8)

/-- The parameter of a piece is smooth. -/
theorem contDiff_pieceParam : ContDiff ℝ ∞ (pieceParam q hη hη') :=
  (exists_pieceParam q hη hη').choose_spec.1

/-- The parameter of a piece has positive speed. -/
theorem deriv_pieceParam_pos (t : ℝ) : 0 < deriv (pieceParam q hη hη') t :=
  (exists_pieceParam q hη hη').choose_spec.2.1 t

/-- The parameter of a piece near an end. -/
theorem pieceParam_eventually (e : Bool) : pieceParam q hη hη' =ᶠ[𝓝 (level e)] fun t =>
    (pieceEnd Γ η q e).1 + (pieceEnd Γ η q e).2 * (t - level e) :=
  (exists_pieceParam q hη hη').choose_spec.2.2 e

/-- The values of the parameter of a piece at the ends. -/
theorem pieceParam_level (e : Bool) : pieceParam q hη hη' (level e) = (pieceEnd Γ η q e).1 := by
  rw [(pieceParam_eventually q hη hη' e).eq_of_nhds]
  simp

/-- The speed of the parameter of a piece at the ends. -/
theorem deriv_pieceParam_level (e : Bool) :
    deriv (pieceParam q hη hη') (level e) = (pieceEnd Γ η q e).2 := by
  rw [(pieceParam_eventually q hη hη' e).deriv_eq]
  simp

/-- The parameter of a piece runs between its values at the ends. -/
theorem pieceParam_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pieceParam q hη hη' t ∈
    Icc (pieceEnd Γ η q false).1 (pieceEnd Γ η q true).1 := by
  rw [← pieceParam_level q hη hη' false, ← pieceParam_level q hη hη' true]
  have hm := (strictMono_of_deriv_pos (deriv_pieceParam_pos q hη hη')).monotone
  exact ⟨hm (by simpa [level] using ht.1), hm (by simpa [level] using ht.2)⟩

/-- Every value between those at the ends is taken. -/
theorem exists_pieceParam_eq {x : ℝ}
    (hx : x ∈ Icc (pieceEnd Γ η q false).1 (pieceEnd Γ η q true).1) :
    ∃ t ∈ Icc (0 : ℝ) 1, pieceParam q hη hη' t = x := by
  rw [← pieceParam_level q hη hη' false, ← pieceParam_level q hη hη' true] at hx
  exact intermediate_value_Icc zero_le_one (contDiff_pieceParam q hη hη').continuous.continuousOn
    (by simpa [level] using hx)

end Param

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C}

/-- The parameter in the unit interval of the point at the parameter `x` of a piece. -/
def foldParam (x : ℝ) : ℝ :=
  if x ≤ 1 then x else x - 1

/-- A curve of period `1` at the folded parameter. -/
theorem apply_foldParam {F : Type*} {g : ℝ → F} {x : ℝ}
    (h : 1 < x → Function.Periodic g 1) : g (foldParam x) = g x := by
  rw [foldParam]
  split
  · rfl
  · next hx => rw [← h (not_le.1 hx) (x - 1), sub_add_cancel]

/-- The piece at a parameter of a ribbon, away from the middle. -/
def pieceOfParam (r : Fin Γ.ribbons) (s : ℝ) : CutPiece Γ :=
  endPiece Γ r (decide (1 / 2 < s))

/-- The parameter of a piece over a parameter of its ribbon. -/
def liftParam (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (s : ℝ) : ℝ :=
  if Γ.annular r = true ∧ s < 1 / 2 then s + 1 else s

/-- **The point of the ribbon under a point of a piece**: its parameter lies in the unit
interval, at distance `η / 2` at least from the middle, and determines the piece and the
parameter of the piece. -/
theorem exists_cutPoint (q : CutPiece Γ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) {x : ℝ}
    (hx : x ∈ Icc (pieceEnd Γ η q false).1 (pieceEnd Γ η q true).1) :
    let r := pieceRibbon Γ q
    foldParam x ∈ Icc (0 : ℝ) 1 ∧ η / 2 ≤ |foldParam x - 1 / 2| ∧
      (Γ.annular r = true → 0 < foldParam x) ∧ q = pieceOfParam r (foldParam x) ∧
      x = liftParam Γ r (foldParam x) ∧ (1 < x → Γ.annular r = true) := by
  rcases q with r | ⟨r, hr⟩
  · cases ha : Γ.annular r
    · simp only [pieceEnd, ha, Bool.false_eq_true, if_false] at hx
      have hf : foldParam x = x := if_pos (by linarith [hx.2])
      simp only [pieceRibbon, Sum.elim_inl, id_eq, hf, pieceOfParam, liftParam, ha]
      refine ⟨⟨hx.1, by linarith [hx.2]⟩, ?_, by simp, ?_, by simp, fun h => ?_⟩
      · rw [abs_of_nonpos (by linarith [hx.2])]
        linarith [hx.2]
      · rw [decide_eq_false (by linarith [hx.2]), endPiece_false]
      · linarith [hx.2]
    · simp only [pieceEnd, ha, if_true] at hx
      simp only [pieceRibbon, Sum.elim_inl, id_eq, pieceOfParam, endPiece_of_annular Γ ha,
        liftParam, ha, true_and, forall_const, implies_true, and_true]
      unfold foldParam
      split
      · next h1 =>
        rw [if_neg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1])]
        exact ⟨⟨by linarith [hx.1], h1⟩, by linarith [hx.1], by linarith [hx.1], rfl⟩
      · next h1 =>
        push Not at h1
        rw [if_pos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
        exact ⟨⟨by linarith, by linarith [hx.2]⟩, by linarith [hx.2], by linarith,
          (sub_add_cancel x 1).symm⟩
  · simp only [pieceEnd] at hx
    have hf : foldParam x = x := if_pos hx.2
    simp only [pieceRibbon, Sum.elim_inr, hf, pieceOfParam, liftParam, hr]
    refine ⟨⟨by linarith [hx.1], hx.2⟩, ?_, by simp, ?_, by simp, fun h => ?_⟩
    · rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.1]
    · rw [decide_eq_true (by linarith [hx.1]), endPiece_true Γ hr]
    · linarith [hx.2]

end StandardForms.SkeinBaseChange

end
