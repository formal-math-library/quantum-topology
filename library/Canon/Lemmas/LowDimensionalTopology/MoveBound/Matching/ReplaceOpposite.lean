/-
A lighter surface from paths side by side with opposite sectors.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.ContractPairs
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.OppositeSheet
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.PieceCount

/-!
# Opposite sectors give a lighter surface

The surface with a copy of the first disc beside is again a disc: the flags in between fold onto
those at the first path outside its disc, and a folded class holds at most two short chords.  Then
all pairs of a copy and its partner are contracted, starting from a short chord and passing on
along the paths.

## Main results

* `LowDimensionalTopology.Matching.card_fixed_le_two_mul_numCircles`: few fixed flags in a class.
* `LowDimensionalTopology.Matching.Sheet.isSpherical_of_one_le_eulerChar`: discs from a lower bound.
* `LowDimensionalTopology.Matching.Sheet.PiecePair.exists_replace_opposite`: **the lighter surface**.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces NormalSurfaces.Knottedness
open NormalSurfaces.FlagMove
open scoped Classical

/-- A class of two involutions, one without fixed flags, holds at most two fixed flags of the
other. -/
theorem card_fixed_le_two_mul_numCircles {Φ : Type*} [Finite Φ] {a b : Perm Φ}
    (ha : ∀ φ, a (a φ) = φ) (haf : ∀ φ, a φ ≠ φ) (hb : ∀ φ, b (b φ) = φ) :
    Nat.card {x // b x = x} ≤ 2 * numCircles a b := by
  have h := numCircles_double_add (a := a) hb ha haf
  have hle : circleSetoid (doublePerm a) (doubleSwap b hb) ≤
      Setoid.ker fun u : Φ × Bool => Quotient.mk (circleSetoid a b) u.1 := by
    refine circleSetoid_le (fun u => Quotient.sound (circleSetoid_left a b u.1)) fun u => ?_
    refine Quotient.sound ?_
    have := circleSetoid_right a b u.1
    rw [doubleSwap_apply]
    split <;> first | exact Setoid.refl' _ _ | exact this
  have : numCircles a b ≤ numCircles (doublePerm a) (doubleSwap b hb) :=
    Nat.card_le_card_of_surjective (Quotient.lift _ fun u v e => hle e) fun q => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk _ (x, false), rfl⟩
  omega

namespace Sheet

variable {n : ℕ} [NeZero n] {R : Rim n} {S : Sheet R}

/-- **A connected sheet of Euler characteristic at least one is spherical.** -/
theorem isSpherical_of_one_le_eulerChar (hc : S.IsConnected)
    (he : 1 ≤ eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)) :
    S.IsSpherical := by
  have hb := S.isBorderedSurface
  obtain ⟨x, -, hx⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have hd := hb.isConnected_double hc hx
  have hcard : Nat.card (Quotient (flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts))
      S.doublePolygon)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩, ⟨Quotient.mk _ (x, false)⟩⟩
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    exact Quotient.sound (hd _ _)
  have h := FlagMove.defect_nonneg hb.isFlagSurface_double
  rw [FlagMove.defect, hb.eulerChar_double, hcard] at h
  exact S.isSpherical_of_eulerChar hc (by omega)

/-- Flags at one interior point are joined. -/
theorem flagSetoid_of_point {T : Sheet R} {u v : R.Flag T.pts} {p : Fin n × ℤ}
    (hu : u.1.2.1 = .inl p) (hv : v.1.2.1 = .inl p) :
    flagSetoid T.changeEnd (R.changeSide T.pts) (R.changePolygon T.pts) u v :=
  (le_sup_right : circleSetoid (R.changeSide T.pts) (R.changePolygon T.pts) ≤
    flagSetoid T.changeEnd (R.changeSide T.pts) (R.changePolygon T.pts)) (circle_of_point hu hv)

namespace PiecePair

variable {m : ℕ} (D : S.PiecePair m)

omit [NeZero n] in
/-- The changes of the side in between have no fixed flag. -/
theorem outSide_spec : (∀ z, D.outSide (D.outSide z) = z) ∧ ∀ z, D.outSide z ≠ z :=
  ⟨fun z => Subtype.ext (S.isBorderedSurface.invol₁ z.1),
    fun z e => S.isBorderedSurface.ne₁ z.1 (congrArg Subtype.val e)⟩

/-- **The flags in between**: at most two for each chord of the path and two for each folded
class. -/
theorem card_outFlags_le :
    Nat.card D.outFlags ≤ 2 * (m + 2) + 2 * numCircles D.outSide D.outEnd := by
  have hb := S.isBorderedSurface
  have := Fintype.ofFinite D.outFlags
  rw [← Nat.card_congr (Equiv.sumCompl fun z : D.outFlags => R.changePolygon S.pts z.1 ∈ D.A),
    Nat.card_sum]
  refine Nat.add_le_add ?_ ?_
  · rw [← (D.P.card_frontier D.frontierA).1]
    refine Nat.card_le_card_of_injective
      (fun z => ⟨⟨R.changePolygon S.pts z.1.1, z.2⟩, by simpa [hb.invol₂] using z.1.2.1⟩)
      fun a b e => ?_
    simp only [Subtype.mk.injEq] at e
    exact Subtype.ext (Subtype.ext ((R.changePolygon S.pts).injective e))
  · refine le_trans ?_ (card_fixed_le_two_mul_numCircles D.outSide_spec.1 D.outSide_spec.2
      fun z => Function.Involutive.toPerm_involutive _ z)
    refine Nat.card_le_card_of_injective (fun z => ⟨z.1, dif_neg z.2⟩) fun a b e => ?_
    exact Subtype.ext (Subtype.mk.inj e)

variable (h : ¬ D.SameSector)

/-- **The polygons** of the copy, the rest and the folded classes in between are all polygons of
the surface. -/
theorem numCircles_add_le :
    numCircles (S.changeEnd.subtypePerm D.pieceA.mem₀)
        ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁) +
      numCircles (S.changeEnd.subtypePerm (apply_mem_compl_iff D.pieceB.mem₀))
        ((R.changeSide S.pts).subtypePerm (apply_mem_compl_iff D.pieceB.mem₁)) +
      numCircles D.outSide D.outEnd ≤
    numCircles (D.oppositeSurface h).changeEnd (R.changeSide (D.oppositeSurface h).pts) := by
  set sA := circleSetoid (S.changeEnd.subtypePerm D.pieceA.mem₀)
    ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
  set sR := circleSetoid (S.changeEnd.subtypePerm (apply_mem_compl_iff D.pieceB.mem₀))
    ((R.changeSide S.pts).subtypePerm (apply_mem_compl_iff D.pieceB.mem₁))
  set sZ := circleSetoid D.outSide D.outEnd
  let lab : (D.A ⊕ D.outFlags) ⊕ ((D.Bᶜ : Set (R.Flag S.pts)) ⊕ D.outFlags) →
      (Quotient sA ⊕ Quotient sR) ⊕ Quotient sZ :=
    Sum.elim (Sum.elim (fun a => .inl (.inl ⟦a⟧)) fun z => .inr ⟦z⟧)
      (Sum.elim (fun r => .inl (.inr ⟦r⟧)) fun z => .inr ⟦z⟧)
  let g : R.Flag (D.oppositeSurface h).pts → (Quotient sA ⊕ Quotient sR) ⊕ Quotient sZ :=
    fun u => lab ((D.oppositeFlags h).symm u)
  have hle : circleSetoid (D.oppositeSurface h).changeEnd
      (R.changeSide (D.oppositeSurface h).pts) ≤ Setoid.ker g := by
    refine circleSetoid_le (fun u => ?_) fun u => ?_ <;> obtain ⟨u, rfl⟩ :=
      (D.oppositeFlags h).surjective u <;> show g _ = g _
    · rcases u with (a | z) | (r | z)
      · rw [D.changeEnd_copy]
        simp only [g, Equiv.symm_apply_apply, lab, Sum.elim_inl]
        exact congrArg (Sum.inl ∘ Sum.inl) (Quotient.sound (circleSetoid_left _ _ a))
      · by_cases hA : R.changePolygon S.pts z.1 ∈ D.A
        · rw [(D.changeEnd_out h hA).1]
          simp only [g, Equiv.symm_apply_apply, lab, Sum.elim_inl, Sum.elim_inr]
          exact congrArg Sum.inr (Quotient.sound (circleSetoid_right _ _ z))
        · rw [(D.changeEnd_turn h hA).1]
          simp [g, lab]
      · rw [D.changeEnd_rest]
        simp only [g, Equiv.symm_apply_apply, lab, Sum.elim_inl, Sum.elim_inr]
        exact congrArg (Sum.inl ∘ Sum.inr) (Quotient.sound (circleSetoid_left _ _ r))
      · by_cases hA : R.changePolygon S.pts z.1 ∈ D.A
        · rw [(D.changeEnd_out h hA).2]
          simp only [g, Equiv.symm_apply_apply, lab, Sum.elim_inr]
          exact congrArg Sum.inr (Quotient.sound (circleSetoid_right _ _ z))
        · rw [(D.changeEnd_turn h hA).2]
          simp [g, lab]
    · rw [D.changeSide_oppositeFlag]
      rcases u with (a | z) | (r | z) <;>
        simp only [g, Equiv.symm_apply_apply, lab, sideParts, Sum.map_inl, Sum.map_inr,
          Sum.elim_inl, Sum.elim_inr]
      · exact congrArg (Sum.inl ∘ Sum.inl) (Quotient.sound (circleSetoid_right _ _ a))
      · exact congrArg Sum.inr (Quotient.sound (circleSetoid_left _ _ z))
      · exact congrArg (Sum.inl ∘ Sum.inr) (Quotient.sound (circleSetoid_right _ _ r))
      · exact congrArg Sum.inr (Quotient.sound (circleSetoid_left _ _ z))
  unfold numCircles
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Quotient.lift g fun u v e => hle e) ?_
  rintro ((q | q) | q) <;> obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  · exact ⟨⟦D.oppositeFlags h (.inl (.inl a))⟧,
      congrArg lab ((D.oppositeFlags h).symm_apply_apply _)⟩
  · exact ⟨⟦D.oppositeFlags h (.inr (.inl a))⟧,
      congrArg lab ((D.oppositeFlags h).symm_apply_apply _)⟩
  · exact ⟨⟦D.oppositeFlags h (.inl (.inr a))⟧,
      congrArg lab ((D.oppositeFlags h).symm_apply_apply _)⟩

/-- The polygons of a surface are at most those of a piece and of the rest. -/
theorem numCircles_le_add {K : Set (R.Flag S.pts)} (h₀ : ∀ x, S.changeEnd x ∈ K ↔ x ∈ K)
    (h₁ : ∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K) :
    numCircles S.changeEnd (R.changeSide S.pts) ≤
      numCircles (S.changeEnd.subtypePerm h₀) ((R.changeSide S.pts).subtypePerm h₁) +
        numCircles (S.changeEnd.subtypePerm (apply_mem_compl_iff h₀))
          ((R.changeSide S.pts).subtypePerm (apply_mem_compl_iff h₁)) := by
  unfold numCircles
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Sum.elim
    (Quotient.map Subtype.val fun u v e =>
      circleSetoid_map Subtype.val (fun _ => rfl) (fun _ => rfl) e)
    (Quotient.map Subtype.val fun u v e =>
      circleSetoid_map Subtype.val (fun _ => rfl) (fun _ => rfl) e)) fun q => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  by_cases hx : x ∈ K
  · exact ⟨.inl ⟦⟨x, hx⟩⟧, rfl⟩
  · exact ⟨.inr ⟦⟨x, hx⟩⟧, rfl⟩

/-- The weight with the copy beside. -/
theorem weight_oppositeSurface :
    (D.oppositeSurface h).weight + (S.innerPts D.Q D.B).card =
      S.weight + (S.piecePts D.A).card :=
  Replacement.weight_result _

/-- **The Euler characteristic** with the copy beside is at least one. -/
theorem one_le_eulerChar_oppositeSurface (hS : S.IsSpherical) (hc : S.IsConnected)
    (hA₁ : eulerChar (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm D.pieceB.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.B).subtypePerm (cutPerm_mem_iff _)) = 1) :
    1 ≤ eulerChar (D.oppositeSurface h).changeEnd (R.changeSide (D.oppositeSurface h).pts)
      (R.changePolygon (D.oppositeSurface h).pts) := by
  have e' := (D.oppositeSurface h).four_mul_eulerChar
  have eS := S.four_mul_eulerChar
  rw [S.eulerChar_eq_one hS hc] at eS
  have eA := D.P.four_mul_eulerChar D.pieceA D.frontierA
  have eB := D.Q.four_mul_eulerChar D.pieceB D.frontierB
  rw [hA₁] at eA
  rw [hB₁] at eB
  have f₁ := D.numCircles_add_le h
  have f₂ := numCircles_le_add D.pieceB.mem₀ D.pieceB.mem₁
  have fZ := D.card_outFlags_le
  have hB := D.Q.card_piecePts D.frontierB
  have hw : (D.oppositeSurface h).pts.card + (S.innerPts D.Q D.B).card =
      S.pts.card + (S.piecePts D.A).card := D.weight_oppositeSurface h
  have c₁ := Nat.card_congr (Equiv.Set.sumCompl D.B)
  have c₂ := Nat.card_congr (D.oppositeFlags h)
  simp only [Nat.card_sum] at c₁ c₂
  omega

/-- A flag of the piece at each point of the path. -/
theorem exists_mem_pt (i : Fin (m + 2)) : ∃ φ : D.A, φ.1.1.2.1 = .inl (D.P.pt i) := by
  obtain ⟨k, hk⟩ := mem_piecePts.1 (D.pt_mem_piecePts i)
  obtain ⟨_, b, hb⟩ := mem_chordPts.1 hk
  exact ⟨⟨_, hb⟩, rfl⟩

omit [NeZero n] in
/-- The flag outside along the path. -/
theorem exists_out_level (i : Fin (m + 2)) :
    ∃ z : D.outFlags, R.changePolygon S.pts z.1 ∈ D.A ∧ z.1.1.1 = D.P.level i ∧
      z.1.1.2.1 = .inl (D.P.pt i) := by
  have hf := (D.frontierA (S.flagAt _ (D.P.pt_mem i) (D.P.level i) true)).2
    ⟨i, rfl, Or.inl rfl⟩
  rw [changePolygon_flagAt] at hf
  by_cases e : S.flagAt _ (D.P.pt_mem i) (D.P.level i) true ∈ D.A
  · exact ⟨⟨_, fun e' => hf (iff_of_true e e'), i, rfl⟩, by rwa [changePolygon_flagAt], rfl, rfl⟩
  · refine ⟨⟨_, e, i, rfl⟩, ?_, rfl, rfl⟩
    rw [changePolygon_flagAt]
    exact not_not.1 fun e' => hf (iff_of_false e e')

/-- **A short chord exists** on a connected surface. -/
theorem exists_turn (hc : S.IsConnected) :
    ∃ z : D.outFlags, R.changePolygon S.pts z.1 ∉ D.A := by
  by_contra hall
  push Not at hall
  set U := D.A ∪ D.outFlags
  have hb := S.isBorderedSurface
  have h0 : ∀ x, x ∈ U → S.changeEnd x ∈ U := fun x hx => hx.imp (D.pieceA.mem₀ x).2
    fun hx => D.changeEnd_mem_outFlags hx (hall ⟨x, hx⟩)
  have h1 : ∀ x, x ∈ U → R.changeSide S.pts x ∈ U := fun x hx =>
    hx.imp (D.pieceA.mem₁ x).2 D.changeSide_mem_outFlags.2
  have h2 : ∀ x, x ∈ U → R.changePolygon S.pts x ∈ U := by
    rintro x (hx | hx)
    · refine or_iff_not_imp_left.2 fun hx' => ⟨hx', ?_⟩
      obtain ⟨i, -, hp⟩ := (D.frontierA x).1 fun e => hx' (e.1 hx)
      have hpt : (R.changePolygon S.pts x).1.2.1 = x.1.2.1 := by
        rw [Rim.changePolygon_val]; split <;> rfl
      rcases hp with hp | hp <;> exact ⟨_, hpt.trans hp⟩
    · exact Or.inl (hall ⟨x, hx⟩)
  have hle : flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) ≤
      Setoid.ker (· ∈ U) :=
    flagSetoid_le (fun x => propext ⟨h0 x, fun e => hb.invol₀ x ▸ h0 _ e⟩)
      (fun x => propext ⟨h1 x, fun e => hb.invol₁ x ▸ h1 _ e⟩)
      fun x => propext ⟨h2 x, fun e => hb.invol₂ x ▸ h2 _ e⟩
  obtain ⟨z, hz, -, -⟩ := D.exists_out_level 0
  obtain ⟨x₀, hx₀, hfix⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  rcases (Iff.of_eq (hle (hc (R.changePolygon S.pts z.1) x₀))).1 (Or.inl hz) with e | ⟨-, i, e⟩
  · exact D.pieceA.interior x₀ e hfix
  · exact changePolygon_ne e hfix

/-- **The surface with the copy beside is connected.** -/
theorem isConnected_oppositeSurface (hc : S.IsConnected)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _))) :
    (D.oppositeSurface h).IsConnected := by
  have hb := S.isBorderedSurface
  set L := flagSetoid (D.oppositeSurface h).changeEnd (R.changeSide (D.oppositeSurface h).pts)
    (R.changePolygon (D.oppositeSurface h).pts)
  set E := D.oppositeFlags h
  obtain ⟨z₀, hz₀⟩ := D.exists_turn hc
  have hout : ∀ z : D.outFlags, ∃ i, z.1.1.2.1 = .inl (D.P.pt i) := fun z => z.2.2
  have hcopyPt : ∀ φ, ∀ x, φ ∈ D.A ∨ φ ∈ D.outFlags → φ.1.2.1 = .inl x →
      (D.copyPlace φ).2.1 = .inl (x.1, 3 * x.2 + D.dir x) := fun φ x _ e => by
    simp [copyPlace, e, shift]
  have htwinPt : ∀ (z : D.outFlags) i, z.1.1.2.1 = .inl (D.P.pt i) →
      (D.twinPlace z.1).2.1 = .inl ((D.Q.pt i).1, 3 * (D.Q.pt i).2) := fun z i e => by
    simp [twinPlace, e, shift]
  -- the copy
  obtain ⟨a₀, -⟩ := D.exists_mem_pt 0
  have hA : ∀ a : D.A, L (E (.inl (.inl a₀))) (E (.inl (.inl a))) := fun a => by
    refine (flagSetoid_le (r := L.comap fun a : D.A => E (.inl (.inl a))) (fun a => ?_)
      (fun a => ?_) fun a => ?_) (hAc a₀ a) <;> rw [Setoid.comap_rel]
    · have := flagSetoid_apply₀ (D.oppositeSurface h).changeEnd
        (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
        (E (.inl (.inl a)))
      rwa [D.changeEnd_copy] at this
    · have := flagSetoid_apply₁ (D.oppositeSurface h).changeEnd
        (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
        (E (.inl (.inl a)))
      rwa [D.changeSide_oppositeFlag] at this
    · obtain ⟨x, -, e⟩ := D.exists_piecePts (.inl a.2)
      refine flagSetoid_of_point (hcopyPt a.1 x (.inl a.2) e)
        (hcopyPt _ x (.inl (Subtype.coe_prop _)) ?_)
      show (cutPerm _ hb.invol₂ D.A a.1).1.2.1 = _
      rw [cutPerm_apply]
      split
      · rw [Rim.changePolygon_val]; split <;> exact e
      · exact e
  have hcopy : ∀ z : D.outFlags, L (E (.inl (.inl a₀))) (E (.inl (.inr z))) := fun z => by
    obtain ⟨i, hi⟩ := hout z
    obtain ⟨a, ha⟩ := D.exists_mem_pt i
    exact Setoid.trans' _ (hA a)
      (flagSetoid_of_point (hcopyPt a.1 _ (.inl a.2) ha) (hcopyPt z.1 _ (.inr z.2) hi))
  -- the partners
  have htwin : ∀ z : D.outFlags, L (E (.inr (.inr z₀))) (E (.inr (.inr z))) := by
    choose w hw hk hwp using D.exists_out_level
    have hstep : ∀ i, L (E (.inr (.inr (w i)))) (E (.inr (.inr (w (i + 1))))) := fun i => by
      have := flagSetoid_apply₀ (D.oppositeSurface h).changeEnd
        (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
        (E (.inr (.inr (w i))))
      rw [(D.changeEnd_out h (hw i)).2] at this
      refine Setoid.trans' _ this (flagSetoid_of_point (htwinPt _ (i + 1) ?_)
        (htwinPt _ (i + 1) (hwp _)))
      show (D.outEnd (w i)).1.1.2.1 = _
      rw [show (D.outEnd (w i)).1 = S.changeEnd (w i).1 from congrArg Subtype.val (dif_pos (hw i)),
        changeEnd_val, hk, hwp, D.P.mate_pt]
    have hall : ∀ i, L (E (.inr (.inr (w 0)))) (E (.inr (.inr (w i)))) :=
      Fin.induction (Setoid.refl' _ _) fun i ih => by
        rw [← Fin.coeSucc_eq_succ]; exact Setoid.trans' _ ih (hstep _)
    have hz : ∀ z : D.outFlags, L (E (.inr (.inr (w 0)))) (E (.inr (.inr z))) := fun z => by
      obtain ⟨i, hi⟩ := hout z
      exact Setoid.trans' _ (hall i)
        (flagSetoid_of_point (htwinPt _ i (hwp i)) (htwinPt _ i hi))
    exact fun z => Setoid.trans' _ (Setoid.symm' _ (hz z₀)) (hz z)
  have hbridge : L (E (.inl (.inr z₀))) (E (.inr (.inr z₀))) := by
    have := flagSetoid_apply₀ (D.oppositeSurface h).changeEnd
      (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
      (E (.inl (.inr z₀)))
    rwa [(D.changeEnd_turn h hz₀).1] at this
  -- the rest
  let f : R.Flag S.pts → Quotient L := fun φ =>
    if hφ : φ ∈ D.B then ⟦E (.inr (.inr z₀))⟧ else ⟦E (.inr (.inl ⟨φ, hφ⟩))⟧
  have cross : ∀ (φ : R.Flag S.pts) (hφ : φ ∉ D.B), R.changePolygon S.pts φ ∈ D.B →
      L (E (.inr (.inl ⟨φ, hφ⟩))) (E (.inr (.inr z₀))) := fun φ hφ hB => by
    obtain ⟨j, -, hp⟩ := (D.frontierB φ).1 fun e => hφ (e.2 hB)
    obtain ⟨i, hi⟩ : ∃ i, φ.1.2.1 = .inl (D.Q.pt i) := by
      rcases hp with hp | hp <;> exact ⟨_, hp⟩
    obtain ⟨z, -, -, hzp⟩ := D.exists_out_level i
    refine Setoid.trans' _ (flagSetoid_of_point ?_ (htwinPt z i hzp)) (Setoid.symm' _ (htwin z))
    show shift φ.1.2.1 0 = _
    simp [hi, shift]
  have hf : flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) ≤
      Setoid.ker f := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> show f φ = f _
    · by_cases hφ : φ ∈ D.B
      · simp [f, hφ, (D.pieceB.mem₀ φ).2 hφ]
      · simp only [f, dif_neg hφ, dif_neg fun e => hφ ((D.pieceB.mem₀ φ).1 e)]
        refine Quotient.sound ?_
        have := flagSetoid_apply₀ (D.oppositeSurface h).changeEnd
          (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
          (E (.inr (.inl ⟨φ, hφ⟩)))
        rwa [D.changeEnd_rest] at this
    · by_cases hφ : φ ∈ D.B
      · simp [f, hφ, (D.pieceB.mem₁ φ).2 hφ]
      · simp only [f, dif_neg hφ, dif_neg fun e => hφ ((D.pieceB.mem₁ φ).1 e)]
        refine Quotient.sound ?_
        have := flagSetoid_apply₁ (D.oppositeSurface h).changeEnd
          (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
          (E (.inr (.inl ⟨φ, hφ⟩)))
        rwa [D.changeSide_oppositeFlag] at this
    · by_cases hφ : φ ∈ D.B <;> by_cases hφ' : R.changePolygon S.pts φ ∈ D.B
      · simp [f, hφ, hφ']
      · simp only [f, dif_pos hφ, dif_neg hφ']
        exact Quotient.sound (Setoid.symm' _ (cross _ hφ' (by rwa [hb.invol₂])))
      · simp only [f, dif_pos hφ', dif_neg hφ]
        exact Quotient.sound (cross _ hφ hφ')
      · simp only [f, dif_neg hφ, dif_neg hφ']
        refine Quotient.sound ?_
        have := flagSetoid_apply₂ (D.oppositeSurface h).changeEnd
          (R.changeSide (D.oppositeSurface h).pts) (R.changePolygon (D.oppositeSurface h).pts)
          (E (.inr (.inl ⟨φ, hφ⟩)))
        convert this using 1
        refine Subtype.ext ?_
        simp only [E, oppositeFlags, Equiv.ofBijective_apply, oppositeFlag, Rim.changePolygon_val,
          PieceShift.meets_shift]
        split <;> rfl
  obtain ⟨b₀, hb₀, hb₀'⟩ : ∃ b, b ∈ D.B ∧ ∀ φ ∉ D.B, f b = f φ := by
    have hq := (D.frontierB (S.flagAt _ (D.Q.pt_mem 0) (D.Q.level 0) true)).2 ⟨0, rfl, Or.inl rfl⟩
    by_cases e : S.flagAt _ (D.Q.pt_mem 0) (D.Q.level 0) true ∈ D.B
    · exact ⟨_, e, fun φ _ => hf (hc _ φ)⟩
    · exact ⟨_, not_not.1 fun e' => hq (iff_of_false e e'), fun φ _ => hf (hc _ φ)⟩
  have hall : ∀ u, L (E (.inr (.inr z₀))) u := fun u => by
    obtain ⟨(a | z) | (r | z), rfl⟩ := E.surjective u
    · exact Setoid.trans' _ (Setoid.symm' _ hbridge)
        (Setoid.trans' _ (Setoid.symm' _ (hcopy z₀)) (hA a))
    · exact Setoid.trans' _ (Setoid.symm' _ hbridge)
        (Setoid.trans' _ (Setoid.symm' _ (hcopy z₀)) (hcopy z))
    · have := hb₀' r.1 r.2
      simp only [f, dif_pos hb₀, dif_neg r.2] at this
      exact Quotient.exact this
    · exact htwin z
  exact fun u v => Setoid.trans' _ (Setoid.symm' _ (hall u)) (hall v)

/-- **Opposite sectors give a lighter surface**: the copy beside, with all pairs contracted. -/
theorem exists_replace_opposite (hS : S.IsSpherical) (hc : S.IsConnected)
    (hAc : FlagSurface.IsConnected (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)))
    (hA₁ : eulerChar (S.changeEnd.subtypePerm D.pieceA.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceA.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.A).subtypePerm (cutPerm_mem_iff _)) = 1)
    (hB₁ : eulerChar (S.changeEnd.subtypePerm D.pieceB.mem₀)
      ((R.changeSide S.pts).subtypePerm D.pieceB.mem₁)
      ((cutPerm _ S.isBorderedSurface.invol₂ D.B).subtypePerm (cutPerm_mem_iff _)) = 1)
    (h : ¬ D.SameSector) :
    ∃ S' : Sheet R, S'.IsSpherical ∧
      S'.weight + (S.innerPts D.Q D.B).card + (m + 2) ≤ S.weight + (S.innerPts D.P D.A).card := by
  set T := D.oppositeSurface h
  have hsph : T.IsSpherical := isSpherical_of_one_le_eulerChar
    (D.isConnected_oppositeSurface h hc hAc)
    (D.one_le_eulerChar_oppositeSurface h hS hc hA₁ hB₁)
  obtain ⟨⟨z, hz, i₀, hi₀⟩, hz₀⟩ := D.exists_turn hc
  let ι : ℕ → Fin (m + 2) := fun s => i₀ + cyc m s
  let c : Fin (m + 2) → Fin n × ℤ := fun i =>
    ((D.P.pt i).1, 3 * (D.P.pt i).2 + D.dir (D.P.pt i))
  let q : Fin (m + 2) → Fin n × ℤ := fun i => ((D.Q.pt i).1, 3 * (D.Q.pt i).2)
  let lo : ℕ → Fin n × ℤ := fun s => if D.dir (D.P.pt (ι s)) = 1 then c (ι s) else q (ι s)
  let hi : ℕ → Fin n × ℤ := fun s => if D.dir (D.P.pt (ι s)) = 1 then q (ι s) else c (ι s)
  have hcmem : ∀ i, c i ∈ T.pts := fun i => (R.inl_mem_levelPts _ 0).1
    (Replacement.mem_levelPts_newPts.2 (Or.inr ⟨_, D.pt_mem_piecePts i, by simp [c, shift]; rfl⟩))
  have hqmem : ∀ i, q i ∈ T.pts := fun i => (R.inl_mem_levelPts _ 0).1
    (Replacement.mem_levelPts_newPts.2 (Or.inl ⟨_, (R.inl_mem_levelPts S.pts 0).2 (D.Q.pt_mem i),
      fun y hy e => (mem_innerPts.1 hy).2 i (Sum.inl_injective e), by simp [q, shift]⟩))
  -- nothing of the new surface is between a copy and its partner
  have hgap : ∀ i, (q i).1 = (c i).1 ∧ 0 < D.dir (D.P.pt i) * ((q i).2 - (c i).2) ∧
      ∀ w ∈ T.pts, w.1 = (c i).1 → ¬ (0 < D.dir (D.P.pt i) * (w.2 - (c i).2) ∧
        0 < D.dir (D.P.pt i) * ((q i).2 - w.2)) := by
    intro i
    obtain ⟨a₁, a₂, a₃⟩ := D.adjacent i
    refine ⟨a₁, by rcases D.dir_eq (D.P.pt i) with d | d <;> simp only [c, q, d] at a₂ ⊢ <;> omega,
      fun w hw hwg => ?_⟩
    rcases Replacement.mem_levelPts_newPts.1 ((R.inl_mem_levelPts _ 0).2 hw) with
      ⟨p, hp, -, e⟩ | ⟨⟨g, l⟩, hl, e⟩
    · rcases p with ⟨g, l⟩ | p
      · obtain rfl : w = (g, 3 * l + 0) := Sum.inl_injective e
        obtain rfl : g = (D.P.pt i).1 := hwg
        have := a₃ l ((R.inl_mem_levelPts S.pts 0).1 hp)
        rcases D.dir_eq (D.P.pt i) with d | d <;> simp only [c, q, d] at a₂ this ⊢ <;> omega
      · simp [shift] at e
    · obtain rfl : w = (g, 3 * l + D.dir (g, l)) := Sum.inl_injective e
      obtain rfl : g = (D.P.pt i).1 := hwg
      have hlS := piecePts_subset _ hl
      have := a₃ l hlS
      have hQ : l = (D.Q.pt i).2 → D.dir ((D.P.pt i).1, l) = D.dir (D.P.pt i) := fun el => by
        have : ((D.P.pt i).1, l) = D.Q.pt i := Prod.ext a₁.symm el
        rw [this]
        exact D.dir_target (this ▸ hl)
      rcases D.dir_eq (D.P.pt i) with d | d <;>
        rcases D.dir_eq ((D.P.pt i).1, l) with d' | d' <;>
          simp only [c, q, d, d'] at a₂ this hQ ⊢ <;> omega
  have hpair : ∀ s < m + 2, lo s ∈ T.pts ∧ T.IsSucc (lo s) (hi s) := by
    intro s _
    obtain ⟨g₁, g₂, g₃⟩ := hgap (ι s)
    rcases D.dir_eq (D.P.pt (ι s)) with d | d <;>
      simp only [lo, hi, d, if_true, show ((-1 : ℤ) = 1) = False by simp, if_false] <;>
      rw [d] at g₂ g₃
    · exact ⟨hcmem _, hqmem _, g₁, by omega, fun w hw hg => by
        have := g₃ w hw hg; omega⟩
    · exact ⟨hqmem _, hcmem _, g₁.symm, by omega, fun w hw hg => by
        have := g₃ w hw (hg.trans g₁); omega⟩
  have hι : ∀ s < m + 2, ∀ t < m + 2, ι s = ι t → s = t := fun s hs t ht e =>
    cyc_injOn hs ht (add_left_cancel e)
  have hcq : ∀ i j, c i ≠ q j := fun i j e => by
    have := congrArg Prod.snd e
    simp only [c, q] at this
    rcases D.dir_eq (D.P.pt i) with d | d <;> omega
  have hcc : ∀ i j, c i = c j → i = j := fun i j e => by
    refine D.P.pt_injective (Prod.ext (congrArg Prod.fst e :) ?_)
    have := congrArg Prod.snd e
    simp only [c] at this
    rcases D.dir_eq (D.P.pt i) with d | d <;> rcases D.dir_eq (D.P.pt j) with d' | d' <;> omega
  have hqq : ∀ i j, q i = q j → i = j := fun i j e => by
    refine D.Q.pt_injective (Prod.ext (congrArg Prod.fst e :) ?_)
    have := congrArg Prod.snd e
    simp only [q] at this
    omega
  have hdisj : ∀ s < m + 2, ∀ t < m + 2, lo s ≠ hi t ∧ (lo s = lo t → s = t) := by
    intro s hs t ht
    simp only [lo, hi]
    rcases D.dir_eq (D.P.pt (ι s)) with d | d <;> rcases D.dir_eq (D.P.pt (ι t)) with d' | d' <;>
      simp only [d, d', if_true, show ((-1 : ℤ) = 1) = False by simp, if_false] <;>
      refine ⟨fun e => ?_, fun e => hι s hs t ht ?_⟩
    all_goals first
      | exact hcq _ _ e
      | exact hcq _ _ e.symm
      | exact hcc _ _ e
      | exact hqq _ _ e
      | exact absurd (d.symm.trans ((congrArg (fun i => D.dir (D.P.pt i)) (hcc _ _ e)).trans d'))
          (by norm_num)
      | exact absurd (d.symm.trans ((congrArg (fun i => D.dir (D.P.pt i)) (hqq _ _ e)).trans d'))
          (by norm_num)
      | exact absurd e (hcq _ _)
      | exact absurd e.symm (hcq _ _)
  -- the chords along the paths
  have hcchord : ∀ i, T.mate (D.P.level i) (.inl (c i)) = .inl (c (i + 1)) := fun i => by
    obtain ⟨w, hw, hk, hwp⟩ := D.exists_out_level i
    have e := congrArg (fun u : R.Flag T.pts => u.1.2.1) (D.changeEnd_out h hw).1
    simp only [changeEnd_val, oppositeFlags, Equiv.ofBijective_apply, oppositeFlag, copyPlace,
      show (D.outEnd w).1 = S.changeEnd w.1 from congrArg Subtype.val (dif_pos hw), hk, hwp,
      D.P.mate_pt, shift, Sum.elim_inl] at e ⊢
    exact e
  have hqchord : ∀ i, T.mate (D.P.level i) (.inl (q i)) = .inl (q (i + 1)) := fun i => by
    obtain ⟨w, hw, hk, hwp⟩ := D.exists_out_level i
    have e := congrArg (fun u : R.Flag T.pts => u.1.2.1) (D.changeEnd_out h hw).2
    simp only [changeEnd_val, oppositeFlags, Equiv.ofBijective_apply, oppositeFlag, twinPlace,
      show (D.outEnd w).1 = S.changeEnd w.1 from congrArg Subtype.val (dif_pos hw), hk, hwp,
      D.P.mate_pt, shift, Sum.map_inl, D.target_pt, add_zero] at e ⊢
    exact e
  obtain ⟨S', hS', hle⟩ := exists_weight_add_two_mul_le_of_chain hsph hpair hdisj
    (fun _ => by
      refine ⟨z.1.1, ?_⟩
      have e₁ := congrArg (fun u : R.Flag T.pts => u.1.2.1)
        (D.changeEnd_turn h (z := ⟨z, hz, i₀, hi₀⟩) hz₀).1
      have e₂ := congrArg (fun u : R.Flag T.pts => u.1.2.1)
        (D.changeEnd_turn h (z := ⟨z, hz, i₀, hi₀⟩) hz₀).2
      simp only [changeEnd_val, oppositeFlags, Equiv.ofBijective_apply, oppositeFlag,
        copyPlace, twinPlace, hi₀, shift, Sum.elim_inl, Sum.map_inl, D.target_pt, add_zero]
        at e₁ e₂
      have hι₀ : ι 0 = i₀ := by simp [ι, cyc]
      simp only [lo, hi, hι₀]
      split
      · exact e₁
      · exact e₂)
    fun s _ => Or.inr ⟨D.P.level (ι s), by
      have hs : ι (s + 1) = ι s + 1 := by simp [ι, cyc_succ, add_assoc]
      have hd := D.dir_mate _ (D.P.pt_mem _) (D.P.mate_pt (ι s))
      simp only [lo, hi, hs, hd]
      rcases D.dir_eq (D.P.pt (ι s)) with d | d <;>
        simp [d, hcchord, hqchord]⟩
  refine ⟨S', hS', ?_⟩
  have hw : T.weight + (S.innerPts D.Q D.B).card = S.weight + (S.piecePts D.A).card :=
    D.weight_oppositeSurface h
  have hA := D.P.card_piecePts D.frontierA
  omega

end PiecePair

end Sheet

end LowDimensionalTopology.Matching
