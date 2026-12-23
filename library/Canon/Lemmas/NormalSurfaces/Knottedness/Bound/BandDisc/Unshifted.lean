/-
A band disc exchanged with the sheet above it is parallel to that sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Flow
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Shift
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides

/-!
# Unshifted band discs

Let both sheets beside the frontier of a band disc point into the gaps there, and give up the disc
for a double of the sheet facing it. When the copies make the surface again, twice the shift of a
point, less one for the disc and more one for a double, seen from the upper side, is one number on
the disc. Unless this is minus one, it is one more beyond a glued frontier side, or one less with
the other sign, and it is kept everywhere else. As the surface is connected it is minus one: on
the disc the first copy above a point is the position of the point, and the disc has a parallel
above.

## Main results

* `PatternedComplex.Pattern.IsFacingSheet.hasParallelAbove_of_blow_eq`: the parallel.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I u : Point P.count → Prop}

/-- An inward gap is the upper gap of its two neighbours and of nothing else. -/
theorem IsInwardGap.exists_neighbours {x : Place P.count} (hx : P.IsInwardGap s x) :
    ∃ a b : Point P.count, b.1 = a.1 ∧ b.2.1 = a.2.1 + 1 ∧ s a = true ∧ s b = false ∧
      P.upperGap s a = x ∧ P.upperGap s b = x ∧
      ∀ v, P.upperGap s v = x → v = a ∨ v = b := by
  obtain ⟨a, b, ha, hb, hsa, hsb⟩ := hx
  obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 hb
  refine ⟨a, b, h1.trans (congrArg Sigma.fst ha).symm, ?_, hsa, hsb,
    (upperGap_of_up hsa).trans ha, (upperGap_of_down hsb).trans hb, fun v hv => ?_⟩
  · rw [h2, ← ha]
    simp [Point.place]
  cases hs : s v
  · exact Or.inr (eq_of_gapBefore_eq ((upperGap_of_down hs).symm.trans (hv.trans hb.symm)))
  · exact Or.inl (place_injective ((upperGap_of_up hs).symm.trans (hv.trans ha.symm)))

/-- At an inward gap a point has one partner. -/
theorem IsInwardGap.exists_other {v : Point P.count}
    (hv : P.IsInwardGap s (P.upperGap s v)) : ∃ w, w ≠ v ∧ P.upperGap s w = P.upperGap s v ∧
      ∀ z, P.upperGap s z = P.upperGap s v → z = v ∨ z = w := by
  obtain ⟨a, b, -, -, hsa, hsb, ha, hb, hab⟩ := hv.exists_neighbours
  have hne : b ≠ a := fun e => by simp [e, hsa] at hsb
  rcases hab v rfl with rfl | rfl
  · exact ⟨b, hne, hb, hab⟩
  · exact ⟨a, hne.symm, ha, fun z hz => (hab z hz).symm⟩

/-- The shift of the next point. -/
theorem excess_eq_add (hA : IsArcSystem P.arc) (μ : Point P.count → ℕ) {a b : Point P.count}
    (h₁ : b.1 = a.1) (h₂ : b.2.1 = a.2.1 + 1) :
    P.excess μ b = P.excess μ a + (μ a : ℤ) - 1 := by
  have h : (P.selfCarrier hA).copyStart μ b = (P.selfCarrier hA).copyStart μ a + μ a :=
    Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := a) (q := b) h₁.symm h₂
  rw [P.excess_eq hA, P.excess_eq hA, h, h₂]
  push_cast
  ring

section Shift

variable {μ : Point P.count → ℕ} {mate : Point P.count → Point P.count}
  {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching μ}

/-- Twice the shift of a point, less one for a point given up and more one for a double, seen from
the upper side. -/
private def shiftNumber (s : Point P.count → Bool) (μ : Point P.count → ℕ) (v : Point P.count) :
    ℤ :=
  sideSign (s v) * (2 * P.excess μ v + μ v - 1)

/-- When the copies make the surface again, each dart keeps its number of points. -/
private theorem blownCount_eq (he : Carrier.blow hμ = P) (d : Fin C.size) :
    (P.selfCarrier hA).blownCount μ d = P.count d :=
  congrArg (fun Q : C.Pattern => Q.count d) he

variable (hs : P.IsCoorientation s) (hex : P.IsExchange s μ mate (some true))
  (he : Carrier.blow hμ = P)
include hs hex he

/-- The number is one along a curve. -/
private theorem shiftNumber_arc (hN : P.IsNormal) (v : Point P.count) :
    shiftNumber s μ (P.arc v) = shiftNumber s μ v := by
  have := excess_arc hN he v
  simp only [shiftNumber, hs.arc, sideSign_not, hex.arc]
  linear_combination (-2 * sideSign (s v)) * this

/-- The number is one from both sides of an edge. -/
private theorem shiftNumber_flipPoint (v : Point P.count) :
    shiftNumber s μ (P.flipPoint v) = shiftNumber s μ v := by
  have := P.excess_flipPoint hA hμ.toIsWeight (p := v) (blownCount_eq he v.1)
  simp only [shiftNumber, hs.flip, sideSign_not, hex.flip]
  linear_combination (-2 * sideSign (s v)) * this

/-- The number is kept across the gluing away from the folds. -/
private theorem shiftNumber_gluePoint {v : Point P.count} (hv : mate v = v) :
    shiftNumber s μ (P.gluePoint v) = shiftNumber s μ v := by
  by_cases hk : C.kind v.1 = .glued
  · have e := hex.excess_gluePoint hA hk (by rw [hv]) (blownCount_eq he v.1)
    rw [hv, if_pos rfl] at e
    simp only [shiftNumber, hs.glue v hk, sideSign_not, hex.apply_glue v hk hv]
    linear_combination (-2 * sideSign (s v)) * e
  · rw [P.gluePoint_eq_self hk]

/-- At a fold the two sheets have opposite numbers, and the gluing adds the change of copies. -/
private theorem shiftNumber_fold {a b : Point P.count} (hk : C.kind a.1 = .glued) (hne : b ≠ a)
    (hab : mate a = b) (hfst : b.1 = a.1) :
    shiftNumber s μ b = -shiftNumber s μ a ∧
      shiftNumber s μ (P.gluePoint a) =
        shiftNumber s μ a + 2 - μ a - μ (P.gluePoint b) := by
  have hkb : C.kind b.1 = .glued := by rw [hfst, hk]
  have hba : mate b = a := by rw [← hab, hex.mate_mate a hk]
  have hadd := hex.apply_add a hk (hab ▸ hne)
  rw [hab] at hadd
  have hgm : mate (P.gluePoint b) = P.gluePoint a := by rw [hex.mate_glue b hkb, hba]
  have hgne : P.gluePoint b ≠ P.gluePoint a := fun e => hne (P.gluePoint.injective e)
  have hgk : C.kind (P.gluePoint b).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hkb]
  have hgadd := hex.apply_add _ hgk (by rw [hgm]; exact Ne.symm hgne)
  rw [hgm] at hgadd
  have hfst' : (P.gluePoint a).1 = (P.gluePoint b).1 := by rw [fst_gluePoint, fst_gluePoint, hfst]
  rcases hex.adjacent a hk (hab ▸ hne) with hpos | hpos <;> rw [hab] at hpos
  · obtain ⟨hsa, hsb⟩ := hex.sign_lower a hk (by rw [hab]; exact hpos)
    rw [hab] at hsb
    have e := hex.excess_gluePoint hA hk (by rw [hab]; omega) (blownCount_eq he a.1)
    rw [hab, if_neg hne] at e
    have hstep := excess_eq_add hA μ hfst hpos
    have hgpos : (P.gluePoint a).2.1 = (P.gluePoint b).2.1 + 1 := by
      rw [P.val_gluePoint hk, P.val_gluePoint hkb]
      have := b.2.2
      have : P.count b.1 = P.count a.1 := by rw [hfst]
      omega
    have hstep' := excess_eq_add hA μ hfst' hgpos
    simp only [shiftNumber, hs.glue a hk, hsa, hsb, sideSign, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨?_, ?_⟩
    · linarith [(by exact_mod_cast hadd : (μ a : ℤ) + μ b = 2)]
    · linarith [(by exact_mod_cast hgadd : (μ (P.gluePoint b) : ℤ) + μ (P.gluePoint a) = 2),
        (by exact_mod_cast hadd : (μ a : ℤ) + μ b = 2)]
  · obtain ⟨hsb, hsa⟩ := hex.sign_lower b hkb (by rw [hba]; exact hpos)
    rw [hba] at hsa
    have e := hex.excess_gluePoint hA hkb (by rw [hba]; omega) (blownCount_eq he b.1)
    rw [hba, if_neg hne.symm] at e
    have hstep := excess_eq_add hA μ hfst.symm hpos
    simp only [shiftNumber, hs.glue a hk, hsa, hsb, sideSign, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · linarith [(by exact_mod_cast hadd : (μ a : ℤ) + μ b = 2)]
    · linarith [(by exact_mod_cast hgadd : (μ (P.gluePoint b) : ℤ) + μ (P.gluePoint a) = 2),
        (by exact_mod_cast hadd : (μ a : ℤ) + μ b = 2)]

end Shift

section Parallel

variable {μ : Point P.count → ℕ} {hA : IsArcSystem P.arc}
  {hμ : (P.selfCarrier hA).SolvesMatching μ}

/-- A point given up with the number minus one has a parallel above: the first copy above it is at
its position. -/
private theorem hasParallelAbove_of_shiftNumber (hN : P.IsNormal) (he : Carrier.blow hμ = P)
    {p : Point P.count} (hp0 : μ p = 0) (hΦp : shiftNumber s μ p = -1) :
    P.HasParallelAbove s p := by
  obtain ⟨d, i⟩ := p
  obtain ⟨⟨r, c⟩, hr⟩ := ((P.selfCarrier hA).copyPoint μ).surjective
    ⟨d, Fin.cast (blownCount_eq he d).symm i⟩
  have hrd : r.1 = d := (congrArg Sigma.fst hr :)
  obtain ⟨d', j⟩ := r
  obtain rfl : d' = d := hrd
  have hv : (P.selfCarrier hA).copyStart μ (⟨d', j⟩ : Point P.count) + c.1 = i.1 :=
    ((P.selfCarrier hA).copyPoint_val μ ⟨d', j⟩ c).symm.trans
      (congrArg (fun x : Point ((P.selfCarrier hA).blownCount μ) => x.2.1) hr)
  have hej := P.excess_eq hA μ ⟨d', j⟩
  have hei := P.excess_eq hA μ ⟨d', i⟩
  have hvj : (⟨d', j⟩ : Point P.count).2.1 = j.1 := rfl
  have hvi : (⟨d', i⟩ : Point P.count).2.1 = i.1 := rfl
  have htype : P.curveType ⟨d', i⟩ = P.curveType ⟨d', j⟩ :=
    curveType_eq_of_val_eq he (p := ⟨d', j⟩) (k := i) c.2 (by
      rw [hvj] at hej ⊢
      rw [hej]
      have : ((P.selfCarrier hA).copyStart μ (⟨d', j⟩ : Point P.count) : ℤ) + c.1 = i.1 := by
        exact_mod_cast hv
      linarith)
  have hjc : 0 < μ ⟨d', j⟩ := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hji : j ≠ i := fun e => by
    rw [e, hp0] at hjc
    exact absurd hjc (lt_irrefl 0)
  simp only [shiftNumber, hp0] at hΦp
  cases hsp : s ⟨d', i⟩
  · simp [hsp, sideSign] at hΦp
    have hlt : j < i := lt_of_le_of_ne (not_lt.1 fun hij => by
      have h1 := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ)
        (p := (⟨d', i⟩ : Point P.count)) (q := (⟨d', j⟩ : Point P.count)) rfl hij
      have h1' : ((P.selfCarrier hA).copyStart μ (⟨d', i⟩ : Point P.count) : ℤ) ≤
          (P.selfCarrier hA).copyStart μ (⟨d', j⟩ : Point P.count) := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) h1
      rw [hvi] at hei
      omega) hji
    have hi0 : j.1 < i.1 := hlt
    let k : Fin (P.count d') := ⟨i.1 - 1, by omega⟩
    have hk := hN.curveType_between (i := j) (j := k) (k := i)
      (Fin.le_def.2 (by simp only [k]; omega)) (Fin.le_def.2 (by simp only [k]; omega)) htype.symm
    refine ⟨⟨d', k⟩, fun e => ?_, Or.inl ?_, hk.trans htype.symm⟩
    · have := congrArg (fun x : Point P.count => x.2.1) e
      simp only [k] at this
      omega
    · rw [upperGap_of_down hsp]
      exact Place.ext_val rfl (by simp [Point.place, gapBefore, k]; omega)
  · simp [hsp, sideSign] at hΦp
    have hlt : i < j := lt_of_le_of_ne (not_lt.1 fun hij => by
      have h1 := Carrier.copyStart_add_le (R := P.selfCarrier hA) (w := μ)
        (p := (⟨d', j⟩ : Point P.count)) (q := (⟨d', i⟩ : Point P.count)) rfl hij
      have h1' : ((P.selfCarrier hA).copyStart μ (⟨d', j⟩ : Point P.count) : ℤ) + c.1 <
          (P.selfCarrier hA).copyStart μ (⟨d', i⟩ : Point P.count) := by
        have := c.2
        have hh : (P.selfCarrier hA).copyStart μ (⟨d', j⟩ : Point P.count) + c.1 <
            (P.selfCarrier hA).copyStart μ (⟨d', i⟩ : Point P.count) :=
          lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) h1
        exact_mod_cast hh
      rw [hvi] at hei
      omega) hji.symm
    have hi1 : i.1 + 1 ≤ j.1 := hlt
    let k : Fin (P.count d') := ⟨i.1 + 1, lt_of_le_of_lt hi1 j.2⟩
    have hk := hN.curveType_between (i := i) (j := k) (k := j)
      (Fin.le_def.2 (by simp only [k]; omega)) (Fin.le_def.2 (by simp only [k]; omega)) htype
    refine ⟨⟨d', k⟩, fun e => ?_, Or.inr ?_, hk⟩
    · have := congrArg (fun x : Point P.count => x.2.1) e
      simp only [k] at this
      omega
    · rw [upperGap_of_up hsp]
      exact Place.ext_val rfl (by simp [Point.place, gapBefore, k])

end Parallel

namespace IsFacingSheet

variable (hS : P.IsFacingSheet s A I u)
include hS

/-- The disc is given up. -/
private theorem layerWeight_of_mem {f : Point P.count} (hf : A f) : P.layerWeight A u f = 0 := by
  rcases hS.layerWeight_cases f with ⟨-, e, -⟩ | ⟨-, -, e⟩ | ⟨e, -, -⟩
  exacts [absurd hf e, e, absurd hf e]

/-- At a gap with a frontier end the two points fold. -/
private theorem foldMate_eq {v w : Point P.count} (hk : C.kind v.1 = .glued) (hne : w ≠ v)
    (hw : P.upperGap s w = P.upperGap s v) (hf : P.IsFolded s A I v) :
    P.foldMate s A I v = w := by
  obtain ⟨-, -, -, -, h5⟩ := hS.upperMate_paired hf.isPaired
  rw [(hS.foldMate_spec hk hf).1, h5 w hw hne]

/-- Beside a kept side of the disc there is no fold. -/
private theorem foldMate_of_side {v : Point P.count} (hv : A v) (hkv : C.kind v.1 = .glued)
    (hI : I v) : P.foldMate s A I v = v := by
  by_contra hm
  obtain ⟨f, hf, hf'⟩ := (hS.isFolded_of_foldMate_ne hm).2
  rcases hf' with e | e
  · obtain rfl := hS.disc.apart f v e.1 ⟨f, Setoid.refl' _ f, e⟩ hv hf
    exact e.2 hI
  · have hkf : C.kind f.1 = .glued := by rwa [← fst_upperGap f, hf, fst_upperGap]
    have := hS.disc.apart (P.gluePoint f) (P.gluePoint v) e.1 ⟨_, Setoid.refl' _ _, e⟩
      (hS.disc.mem v hI).2
      (by rw [upperGap_gluePoint hS.coorientation hkf, upperGap_gluePoint hS.coorientation hkv,
        hf])
    obtain rfl := P.gluePoint.injective this
    exact e.2 ((hS.disc.side_glue v).2 hI)

/-- Across a frontier gap the numbers are opposite. -/
private theorem shiftNumber_frontier (hA : IsArcSystem P.arc) {f v : Point P.count} (hf : A f)
    (hI : ¬ I f) (hne : v ≠ f) (hv : P.upperGap s v = P.upperGap s f) :
    ¬ A v ∧ shiftNumber s (P.layerWeight A u) v = -shiftNumber s (P.layerWeight A u) f := by
  have hr : P.IsCutRim A I f := ⟨f, Setoid.refl' _ f, hf, hI⟩
  have hAv : ¬ A v := fun e => hne (hS.disc.apart f v hf hr e hv.symm)
  have h0 := hS.layerWeight_of_mem hf
  have h2 : P.layerWeight A u v = 2 := if_pos ((hS.facing f v ⟨f, rfl, hr⟩ hne hv).2 hf)
  refine ⟨hAv, ?_⟩
  obtain ⟨a, b, hfst, hpos, hsa, hsb, -, -, hab⟩ := (hS.inward f hf hI).exists_neighbours
  have hstep := excess_eq_add hA (P.layerWeight A u) hfst hpos
  rcases hab f rfl with rfl | rfl <;> rcases hab v hv with rfl | rfl
  · exact absurd rfl hne
  · simp only [shiftNumber, hsa, hsb, sideSign, h0, h2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    omega
  · simp only [shiftNumber, hsa, hsb, sideSign, h0, h2, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    omega
  · exact absurd rfl hne

variable {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching (P.layerWeight A u)}
  (he : Carrier.blow hμ = P)
include he

/-- Beyond a glued frontier side the number is one more, or two more and opposite to one of the
disc. -/
private theorem shiftNumber_beyond {f : Point P.count} (hf : A f) (hI : ¬ I f)
    (hk : C.kind f.1 = .glued) (hg : ¬ A (P.gluePoint f)) :
    shiftNumber s (P.layerWeight A u) (P.gluePoint f) =
        shiftNumber s (P.layerWeight A u) f + 1 ∨
      shiftNumber s (P.layerWeight A u) (P.gluePoint f) =
          shiftNumber s (P.layerWeight A u) f + 2 ∧
        ∃ g, A g ∧ shiftNumber s (P.layerWeight A u) (P.gluePoint f) =
          -shiftNumber s (P.layerWeight A u) g := by
  have hs := hS.coorientation
  obtain ⟨w, hwne, hw, -⟩ := (hS.inward f hf hI).exists_other
  have hm := hS.foldMate_eq hk hwne hw ⟨f, rfl, Or.inl ⟨hf, hI⟩⟩
  have h0 := hS.layerWeight_of_mem hf
  have hAw : ¬ A w := fun e =>
    hwne (hS.disc.apart f w hf ⟨f, Setoid.refl' _ f, hf, hI⟩ e hw.symm)
  obtain ⟨-, e₂⟩ := shiftNumber_fold hs hS.isExchange he hk hwne hm
    (by rw [← fst_upperGap w, hw, fst_upperGap])
  have hkw : C.kind w.1 = .glued := by rwa [← fst_upperGap w, hw, fst_upperGap]
  have hgne : P.gluePoint w ≠ P.gluePoint f := fun e => hwne (P.gluePoint.injective e)
  have hgw : P.upperGap s (P.gluePoint w) = P.upperGap s (P.gluePoint f) := by
    rw [upperGap_gluePoint hs hk, upperGap_gluePoint hs hkw, hw]
  by_cases hgA : A (P.gluePoint w)
  · -- the sheets of the disc come from both sides
    have hIw : ¬ I (P.gluePoint w) := fun e =>
      hAw (hS.disc.mem w ((hS.disc.side_glue w).1 e)).1
    refine Or.inr ⟨?_, _, hgA, (hS.shiftNumber_frontier hA hgA hIw hgne.symm hgw.symm).2⟩
    rw [e₂, h0, hS.layerWeight_of_mem hgA]
    push_cast
    ring
  · have hug : ¬ u (P.gluePoint w) := fun e => hg ((hS.facing (P.gluePoint f) (P.gluePoint w)
      ⟨P.gluePoint f, rfl, f, Setoid.symm' _ (circleSetoid_right _ _ f), hf, hI⟩ hgne hgw).1 e)
    have g1 : P.layerWeight A u (P.gluePoint w) = 1 := by
      rw [layerWeight, if_neg hug, if_neg hgA]
    refine Or.inl ?_
    rw [e₂, h0, g1]
    push_cast
    ring

variable (hN : P.IsNormal)
include hN

/-- The number is one on the disc. -/
private theorem shiftNumber_eq_of_mem {v w : Point P.count} (hv : A v) (hw : A w) :
    shiftNumber s (P.layerWeight A u) v = shiftNumber s (P.layerWeight A u) w := by
  have key : ∀ v w, Relation.EqvGen
      (fun a b => A a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) v w →
      shiftNumber s (P.layerWeight A u) v = shiftNumber s (P.layerWeight A u) w := by
    intro v w hvw
    induction hvw with
    | rel a b hab =>
      obtain ⟨hAa, rfl | rfl | rfl⟩ := hab
      · exact (shiftNumber_arc hS.coorientation hS.isExchange he hN a).symm
      · exact (shiftNumber_flipPoint hS.coorientation hS.isExchange he a).symm
      · unfold pieceGlue
        split_ifs with hI
        · by_cases hk : C.kind a.1 = .glued
          · exact (shiftNumber_gluePoint hS.coorientation hS.isExchange he
              (hS.foldMate_of_side hAa hk hI)).symm
          · rw [P.gluePoint_eq_self hk]
        · rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key v w (hS.disc.connected v w hv hw)

/-- Unless the number on the disc is minus one, the points with one more and those of the disc
are carried to each other by the gluing. -/
private theorem shiftNumber_step {f₀ : Point P.count} (hf₀ : A f₀)
    (hne : shiftNumber s (P.layerWeight A u) f₀ ≠ -1) {v : Point P.count}
    (hv : A v ∨
      shiftNumber s (P.layerWeight A u) v = shiftNumber s (P.layerWeight A u) f₀ + 1) :
    A (P.gluePoint v) ∨ shiftNumber s (P.layerWeight A u) (P.gluePoint v) =
      shiftNumber s (P.layerWeight A u) f₀ + 1 := by
  have hconst : ∀ g, A g →
      shiftNumber s (P.layerWeight A u) g = shiftNumber s (P.layerWeight A u) f₀ :=
    fun g hg => hS.shiftNumber_eq_of_mem he hN hg hf₀
  have hone : ∀ f, A f → ¬ I f → C.kind f.1 = .glued → ¬ A (P.gluePoint f) →
      shiftNumber s (P.layerWeight A u) (P.gluePoint f) =
        shiftNumber s (P.layerWeight A u) f + 1 := fun f hf hI hk hg =>
    (hS.shiftNumber_beyond he hf hI hk hg).resolve_right fun ⟨e₁, g, hgA, e₂⟩ => by
      rw [hconst f hf] at e₁
      rw [hconst g hgA, e₁] at e₂
      exact hne (by omega)
  by_cases hk : C.kind v.1 = .glued
  swap
  · rwa [P.gluePoint_eq_self hk]
  by_cases hg : A (P.gluePoint v)
  · exact Or.inl hg
  by_cases hAv : A v
  · have hI : ¬ I v := fun hI => hg (hS.disc.mem v hI).2
    exact Or.inr (by rw [hone v hAv hI hk hg, hconst v hAv])
  have hΦv := hv.resolve_left hAv
  refine Or.inr ?_
  by_cases hm : P.foldMate s A I v = v
  · rw [shiftNumber_gluePoint hS.coorientation hS.isExchange he hm, hΦv]
  exfalso
  obtain ⟨f, hf, hf'⟩ := (hS.isFolded_of_foldMate_ne hm).2
  by_cases hAf : A f
  · -- the sheet above the disc
    have hI : ¬ I f := hf'.elim (fun e => e.2) fun e hI => e.2 ((hS.disc.side_glue f).2 hI)
    have e' := (hS.shiftNumber_frontier hA hAf hI (v := v) (fun h' => hAv (h' ▸ hAf)) hf.symm).2
    rw [hΦv, hconst f hAf] at e'
    simp only [shiftNumber, hS.layerWeight_of_mem hf₀] at e'
    cases s f₀ <;> simp [sideSign] at e' <;> omega
  · -- a sheet beyond the disc
    have e := hf'.resolve_left fun e => hAf e.1
    have hfv : f ≠ v := fun h' => hg (h' ▸ e.1)
    have hkf : C.kind f.1 = .glued := by rwa [← fst_upperGap f, hf, fst_upperGap]
    have e' := hone _ e.1 e.2 (by rw [fst_gluePoint, C.kind_glue, hkf])
      (by rwa [P.gluePoint_gluePoint])
    rw [P.gluePoint_gluePoint, hconst _ e.1] at e'
    obtain ⟨e₁, -⟩ := shiftNumber_fold hS.coorientation hS.isExchange he hkf hfv.symm
      (hS.foldMate_eq hkf hfv.symm hf.symm ⟨f, rfl, Or.inr e⟩)
      (by rw [← fst_upperGap v, ← hf, fst_upperGap])
    rw [e', hΦv] at e₁
    exact hne (by omega)

/-- As the surface is connected the number on the disc is minus one. -/
private theorem shiftNumber_eq_neg_one (hP : P.IsConnected) {p : Point P.count} (hp : A p) :
    shiftNumber s (P.layerWeight A u) p = -1 := by
  obtain ⟨f₀, hf₀, hI₀⟩ := hS.disc.exists_frontier
  rw [hS.shiftNumber_eq_of_mem he hN hp hf₀]
  by_contra hne
  let S : Point P.count → Prop := fun v => A v ∨
    shiftNumber s (P.layerWeight A u) v = shiftNumber s (P.layerWeight A u) f₀ + 1
  have key : ∀ a b, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b → (S a ↔ S b) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with rfl | rfl | rfl
      · exact or_congr (hS.disc.arc x).symm
          (by rw [shiftNumber_arc hS.coorientation hS.isExchange he hN])
      · exact or_congr (hS.disc.flip x).symm
          (by rw [shiftNumber_flipPoint hS.coorientation hS.isExchange he])
      · exact ⟨hS.shiftNumber_step he hN hf₀ hne, fun e =>
          P.gluePoint_gluePoint x ▸ hS.shiftNumber_step he hN hf₀ hne e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨w, hwne, hw, -⟩ := (hS.inward f₀ hf₀ hI₀).exists_other
  obtain ⟨hAw, e'⟩ := hS.shiftNumber_frontier hA hf₀ hI₀ hwne hw
  have := ((key f₀ w (hP f₀ w)).1 (Or.inl hf₀)).resolve_left hAw
  rw [e'] at this
  simp only [shiftNumber, hS.layerWeight_of_mem hf₀] at this
  cases s f₀ <;> simp [sideSign] at this <;> omega

omit he hN in
/-- **The inward case of the band disc lemma**: when the copies make a connected normal surface
again, the disc has a parallel above. -/
theorem hasParallelAbove_of_blow_eq (hN : P.IsNormal) (hP : P.IsConnected)
    {hA : IsArcSystem P.arc} {hμ : (P.selfCarrier hA).SolvesMatching (P.layerWeight A u)}
    (he : Carrier.blow hμ = P) {p : Point P.count} (hp : A p) : P.HasParallelAbove s p :=
  hasParallelAbove_of_shiftNumber hN he (hS.layerWeight_of_mem hp)
    (hS.shiftNumber_eq_neg_one he hN hP hp)

end IsFacingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
