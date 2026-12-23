/-
Compressing a least surface across a seam between two crossed lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BandSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.Bigon
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveBand
import Canon.Lemmas.NormalSurfaces.Knottedness.CurvePinch
import Canon.Lemmas.NormalSurfaces.Knottedness.NearBand
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing

/-!
# Compression across a seam

If a curve of a least surface crosses both lakes at a seam with nothing between it and an end of
the seam, banding the surface to a bigon there splits it. One part is again least; its curve
crosses the seam and all edges crossed before, except perhaps one seam between the same lakes.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.exists_compress`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

/-- The crossings of a bigon. -/
theorem crossings_bigon {x : Fin C.size} (hx : C.kind x = .lake)
    (hx' : C.kind (C.flip x) = .lake) :
    ((bigon hx hx').crossings : ℤ) = if C.mark x then 2 else 0 := by
  classical
  have h := (bigon hx hx').two_mul_crossings
  change _ = ∑ d with C.mark d = true ∧ C.kind d = .lake, bigonCount x d at h
  rw [Finset.sum_filter, ← Finset.sum_subset
      (Finset.subset_univ ({x, C.flip x} : Finset (Fin C.size))) fun e _ he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp [bigonCount, he],
    Finset.sum_pair (C.flip_ne x).symm, C.mark_flip] at h
  simp only [hx, hx', and_true, bigonCount, true_or, or_true, if_true] at h
  split_ifs at h ⊢ <;> omega

namespace Pattern

variable {P : C.Pattern}

/-- A part has a point on a dart with a kept point. -/
theorem crosses_part {keep : Point P.count → Prop} (h : P.IsPartition keep) {x : Point P.count}
    (hx : keep x) : ∃ u : Point (part h).count,
    oldPoint keep u = x ∧ (part h).Crosses u x.1 := by
  obtain ⟨u, rfl⟩ := exists_oldPoint keep hx
  exact ⟨u, rfl, u.2, Setoid.refl' _ u⟩

/-- A free end of an arc parts the other points of its curve from the corner. -/
theorem IsLeastSurface.label_ne_of_isFirst (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {a : Fin C.size} (hk : C.kind a = .lake) {c r : Point P.count} (hc : P.IsFirst a c)
    (hr : P.SameCurve r c) {ℓ : Place P.count → ZMod 2}
    (hℓ : P.IsSideLabel (P.SameCurve r) ℓ) : ℓ c.place ≠ ℓ ⟨a, 0⟩ :=
  h.ne_of_lake hC hℓ hk hc.1 hc.1 hr le_rfl hc.lt_arc

open Classical in
/-- Weights compared by their sums. -/
theorem weights_le_of_sums {Q : C.Pattern}
    (h₁ : ∑ e with C.IsBridge e, Q.count e ≤ ∑ e with C.IsBridge e, P.count e)
    (h₂ : ∑ e with C.kind e = .glued, Q.count e ≤ ∑ e with C.kind e = .glued, P.count e)
    (h₃ : ∑ e, Q.count e ≤ ∑ e, P.count e) : Q.weights ≤ P.weights := by
  rcases h₁.lt_or_eq with hlt | heq
  · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by convert hlt))).le
  rcases h₂.lt_or_eq with hlt | heq'
  · exact (Prod.Lex.toLex_lt_toLex.2
      (Or.inr ⟨by convert heq, Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)⟩)).le
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨by convert heq,
      Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨heq', h₃⟩)⟩)

open Classical in
/-- Weights compared strictly by their sums. -/
theorem weights_lt_of_sums {Q : C.Pattern}
    (h₁ : ∑ e with C.IsBridge e, Q.count e ≤ ∑ e with C.IsBridge e, P.count e)
    (h₂ : ∑ e with C.kind e = .glued, Q.count e ≤ ∑ e with C.kind e = .glued, P.count e)
    (h₃ : ∑ e, Q.count e < ∑ e, P.count e) : Q.weights < P.weights := by
  rcases h₁.lt_or_eq with hlt | heq
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by convert hlt))
  rcases h₂.lt_or_eq with hlt | heq'
  · exact Prod.Lex.toLex_lt_toLex.2
      (Or.inr ⟨by convert heq, Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)⟩)
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by convert heq,
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq', h₃⟩)⟩)

/-- The signs of a curve at its first points in the two lakes at a seam agree. -/
theorem IsLeastSurface.sign_eq_of_isFirst (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {x : Fin C.size} (hx : C.kind x = .lake) (hkr : C.kind (C.rot x) = .lake)
    {c c' : Point P.count} (hc : P.IsFirst x c) (hc' : P.IsFirst (C.rot x) c')
    (hsame : P.SameCurve c c') {s : Point P.count → Bool} (hs : P.IsCoorientation s) :
    s c' = s c := by
  obtain ⟨ℓ, hℓ⟩ := exists_curveLabel hC c
  have e₁ := h.label_ne_of_isFirst hC hx hc (SameCurve.refl c) hℓ
  have e₂ := h.label_ne_of_isFirst hC hkr hc' hsame hℓ
  rw [hℓ.tail x] at e₂
  have e := hℓ.add_sign_eq (sameCurve_arc_iff c) (sameCurve_flipPoint_iff c) hs
    (SameCurve.refl c) hsame
  generalize ℓ c.place = u, ℓ c'.place = v, ℓ ⟨x, 0⟩ = w at e e₁ e₂
  generalize s c = a, s c' = b at e ⊢
  revert u v w a b
  decide

section

variable {x : Fin C.size} (hx : C.kind x = .lake) (hx' : C.kind (C.flip x) = .lake)
include hx hx'

/-- The far point of a bigon at its tail is joined to the near one. -/
theorem arc_bigonPoint : (bigon hx hx').arc (bigonPoint hx hx' 1) = bigonPoint hx hx' 0 :=
  Point.ext_val rfl (show bigonCount x x - 1 - 1 = 0 by simp [bigonCount])

/-- The points of a bigon seen from the other side. -/
theorem flipPoint_bigonPoint (i : Fin 2) :
    ((bigon hx hx').flipPoint (bigonPoint hx hx' i)).1 = C.flip x ∧
      ((bigon hx hx').flipPoint (bigonPoint hx hx' i)).2.1 = 1 - i.1 := by
  refine ⟨(bigon hx hx').fst_flipPoint _, ?_⟩
  rw [(bigon hx hx').val_flipPoint]
  show bigonCount x x - 1 - i.1 = 1 - i.1
  simp [bigonCount]

/-- The points of a bigon on the other side are joined. -/
theorem arc_flipPoint_bigonPoint :
    (bigon hx hx').arc ((bigon hx hx').flipPoint (bigonPoint hx hx' 0)) =
      (bigon hx hx').flipPoint (bigonPoint hx hx' 1) := by
  obtain ⟨d₀, v₀⟩ := flipPoint_bigonPoint hx hx' 0
  obtain ⟨d₁, v₁⟩ := flipPoint_bigonPoint hx hx' 1
  refine Point.ext_val (d₀.trans d₁.symm) ?_
  show bigonCount x _ - 1 - ((bigon hx hx').flipPoint (bigonPoint hx hx' 0)).2.1 = _
  rw [v₀, v₁, bigonCount_point ((bigon hx hx').flipPoint (bigonPoint hx hx' 0))]
  rfl

/-- The far point of a bigon faces the first free arc in the lake of its dart. -/
theorem isBandable_bigon {c : Point P.count} (hc : P.IsFirst x c) :
    (beside (isOuter_bigon hx hx') P).IsBandable
      (outerPoint (isOuter_bigon hx hx') (bigonPoint hx hx' 1))
      (innerPoint (isOuter_bigon hx hx') c) := by
  have hB := isOuter_bigon hx hx'
  have hlow : ∀ i : Fin 2, i.1 < bigonLow x x := fun i => by simp [bigonLow, i.2]
  have hpos : ∀ i : Fin 2,
      rimPos x (outerPoint (P := P) hB (bigonPoint hx hx' i)) = i.1 + 1 := fun i =>
    (rimPos_self (outerPoint (P := P) hB (bigonPoint hx hx' i))).trans
      (congrArg (· + 1) (if_pos (hlow i)))
  refine isBandable_beside hB (a := x) (q := bigonPoint hx hx' 1) (c := c) (by rw [hx]; decide)
    (Perm.SameCycle.refl _ _) hc
    (Or.inl fun z hz => rimPos_outerPoint_lt hB (q := bigonPoint hx hx' 1) rfl (hlow 1) hz)
    fun e => ?_
  rw [arc_bigonPoint] at e
  have e' := (between_place_iff (p := outerPoint hB (bigonPoint hx hx' 1))
    (q := innerPoint hB c) (r := outerPoint hB (bigonPoint hx hx' 0)) (d := x)
    (Perm.SameCycle.refl _ _) hc.1 (Perm.SameCycle.refl _ _)).1 e
  have hlt : rimPos x (outerPoint (P := P) hB (bigonPoint hx hx' 1)) < rimPos x (innerPoint hB c) :=
    rimPos_outerPoint_lt (P := P) hB (q := bigonPoint hx hx' 1) rfl (hlow 1) hc.1
  have e₀ : rimPos x (outerPoint (P := P) hB (bigonPoint hx hx' 0)) = 1 := hpos 0
  have e₁ : rimPos x (outerPoint (P := P) hB (bigonPoint hx hx' 1)) = 2 := hpos 1
  rw [e₀, e₁] at e'
  rw [e₁] at hlt
  omega

/-- The near point of a bigon faces the first free arc in the other lake. -/
theorem isBandable_bigon_flip {c' : Point P.count} (hc' : P.IsFirst (C.rot x) c') :
    (beside (isOuter_bigon hx hx') P).IsBandable
      (outerPoint (isOuter_bigon hx hx') ((bigon hx hx').flipPoint (bigonPoint hx hx' 0)))
      (innerPoint (isOuter_bigon hx hx') c') := by
  have hB := isOuter_bigon hx hx'
  have hreg : ∀ i : Fin 2,
      C.SameRegion (C.rot x) ((bigon hx hx').flipPoint (bigonPoint hx hx' i)).1 := fun i => by
    rw [(flipPoint_bigonPoint hx hx' i).1]
    exact (sameRegion_flip_rot x).symm
  have hnext : ∀ i : Fin 2,
      C.next ((bigon hx hx').flipPoint (bigonPoint hx hx' i)).1 = C.rot x := fun i => by
    rw [(flipPoint_bigonPoint hx hx' i).1]
    exact C.next_flip x
  have hlo : ∀ i : Fin 2,
      bigonLow x ((bigon hx hx').flipPoint (bigonPoint hx hx' i)).1 = 0 := fun i => by
    rw [(flipPoint_bigonPoint hx hx' i).1]
    exact if_neg (C.flip_ne x)
  refine isBandable_beside hB (a := C.rot x)
    (q := (bigon hx hx').flipPoint (bigonPoint hx hx' 0)) (c := c')
    (by rw [kind_rot, hx']; decide) (hreg 0) hc'
    (Or.inr fun z hz => rimPos_innerPoint_lt hB (hnext 0) (by rw [hlo 0]; exact Nat.zero_le _) hz)
    fun e => ?_
  rw [arc_flipPoint_bigonPoint] at e
  have e' := (between_place_iff
    (p := outerPoint hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 0)))
    (q := innerPoint hB c') (r := outerPoint hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 1)))
    (d := C.rot x) (hreg 0) hc'.1 (hreg 1)).1 e
  have h₁ := rimPos_innerPoint_lt (P := P) hB
    (q := (bigon hx hx').flipPoint (bigonPoint hx hx' 1)) (hnext 1)
    (by rw [hlo 1]; exact Nat.zero_le _) hc'.1
  have hlt : rimPos (C.rot x)
        (outerPoint (P := P) hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 1))) <
      rimPos (C.rot x)
        (outerPoint (P := P) hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 0))) := by
    obtain ⟨d₀, v₀⟩ := flipPoint_bigonPoint hx hx' 0
    obtain ⟨d₁, v₁⟩ := flipPoint_bigonPoint hx hx' 1
    simp only [rimPos, outerPoint]
    rw [hlo 0, hlo 1, if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _), v₀, v₁, d₀, d₁]
    simp only [Fin.val_zero, Fin.val_one]
    omega
  generalize rimPos (C.rot x) (innerPoint hB c') = a at e' h₁
  generalize rimPos (C.rot x)
    (outerPoint (P := P) hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 0))) = b at e' hlt
  generalize rimPos (C.rot x)
    (outerPoint (P := P) hB ((bigon hx hx').flipPoint (bigonPoint hx hx' 1))) = d at e' h₁ hlt
  omega

/-- The crossings of a bigon are two at most. -/
theorem crossings_bigon_le_two : ((bigon hx hx').crossings : ℤ) ≤ 2 := by
  rw [crossings_bigon hx hx']
  split_ifs <;> norm_num

end

/-- A band from a connected surface to a curve beside it leaves everything joined. -/
theorem joined_band_beside {D : C.Pattern} {low : Fin C.size → ℕ} (hB : D.IsOuter low)
    (hP : P.IsConnected) (hD : ∀ a b : Point D.count, D.SameCurve a b) {b : Point D.count}
    {c : Point P.count} (hb : (beside hB P).IsBandable (outerPoint hB b) (innerPoint hB c))
    (hk : C.kind b.1 ≠ .glued) (z : Point (beside hB P).count) :
    (band hb).Joined (outerPoint hB b) z := by
  obtain ⟨hpair, hkeep⟩ := sameCurve_band_of_not hb hk
    fun e => not_flagSetoid_beside hB c b e.joined
  obtain ⟨w | w, rfl⟩ := (besideEquiv hB).surjective z
  · refine Setoid.trans' _ (sameCurve_band_self hb hk).joined
      (joined_le_band hb hk hpair.joined ?_)
    exact FlagSurface.flagSetoid_le (r := (beside hB P).Joined.comap (innerPoint hB))
      (fun y => show (beside hB P).Joined _ _ from besideArc_innerPoint hB y ▸
        FlagSurface.flagSetoid_apply₀ (beside hB P).arc _ _ _)
      (fun y => show (beside hB P).Joined _ _ from (flipPoint_beside hB).1 y ▸
        FlagSurface.flagSetoid_apply₁ _ (beside hB P).flipPoint _ _)
      (fun y => show (beside hB P).Joined _ _ from (gluePoint_beside hB).1 y ▸
        FlagSurface.flagSetoid_apply₂ _ _ (beside hB P).gluePoint _)
      (hP.flags c w)
  · exact (hkeep (sameCurve_outerPoint hB (hD b w))).joined

/-- **A band along one curve of a surface costing little more than a least one disconnects it.** -/
theorem IsLeastSurface.not_joined_band (h : P.IsLeastSurface) {U : C.Pattern}
    {σ : Point U.count → Bool} (hσ : U.IsCoorientation σ) (hn : ¬ C.IsNull (U.signedCount σ))
    (hcost : U.cost ≤ P.cost + 3) {p q : Point U.count} (hb : U.IsBandable p q)
    (hk : C.kind p.1 ≠ .glued) (hsame : U.SameCurve p q) (hsign : σ p ≠ σ q) :
    ¬ (band hb).Joined p (U.arc p) := fun e =>
  h.false_of_rank_lt (Q := band hb) (t := σ) (isCoorientation_band hσ hb hsign) hn
    (rank_lt_of_cost_lt (by have := cost_band_add_four_le hσ hb hk hsame hsign e; omega))

/-- **A surface banded to a bigon across a seam between two of its crossed lakes** falls apart in
two, with the points of the bigon on the seam in different parts. -/
theorem IsLeastSurface.exists_split_bigon (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {x : Fin C.size} (hx : C.kind x = .lake) (hx' : C.kind (C.flip x) = .lake)
    {c c' : Point P.count} (hc : P.IsFirst x c) (hc' : P.IsFirst (C.rot x) c')
    (hsame : P.SameCurve c c') :
    ∃ (W : C.Pattern) (σ : Point W.count → Bool) (ι : Point P.count → Point W.count)
      (o₀ o₁ : Point W.count) (w₀ w₁ : Point P.count),
      (∀ e, W.count e = P.count e + bigonCount x e) ∧ W.IsCoorientation σ ∧
      ¬ C.IsNull (W.signedCount σ) ∧ W.cost ≤ P.cost + (if C.mark x then 2 else 0) ∧
      ((∀ z, (ι z).1 = z.1) ∧ (∀ z, W.flipPoint (ι z) = ι (P.flipPoint z)) ∧
        (o₀.1 = x ∧ o₁.1 = x) ∧
        (∀ z, o₀ ≠ ι z ∧ W.flipPoint o₀ ≠ ι z ∧ o₁ ≠ ι z ∧ W.flipPoint o₁ ≠ ι z)) ∧
      ((¬ W.Joined o₀ o₁ ∧ ∀ z, W.Joined o₀ z ∨ W.Joined o₁ z) ∧
        W.Joined o₀ (ι w₀) ∧ W.Joined o₁ (ι w₁)) ∧
      ∀ z, P.SameCurve c z → W.SameCurve o₀ (ι z) ∨ W.SameCurve o₁ (ι z) := by
  obtain ⟨s, hs, hn⟩ := h.1
  have hkr : C.kind (C.rot x) = .lake := (kind_rot x).trans hx'
  have hsgn : s c' = s c := h.sign_eq_of_isFirst hC.spherical hx hkr hc hc' hsame hs
  set hB := isOuter_bigon hx hx' with hBdef
  set U := beside hB P with hUdef
  set σ := besideSign hB s (bigonSign x (s c)) with hσdef
  have hUs : U.IsCoorientation σ :=
    isCoorientation_beside hB hs (isCoorientation_bigon hx hx' (s c))
  obtain ⟨vi, vo⟩ := besideSign_apply (P := P) hB s (bigonSign x (s c))
  obtain ⟨hd₀, hv₀⟩ := flipPoint_bigonPoint hx hx' 0
  set b₁ := bigonPoint hx hx' 1 with hb₁def
  set f₀ := (bigon hx hx').flipPoint (bigonPoint hx hx' 0) with hf₀def
  have hb₁ := isBandable_bigon hx hx' hc
  have hb₂' := isBandable_bigon_flip hx hx' hc'
  have hk₁ : C.kind b₁.1 ≠ .glued := by
    show C.kind x ≠ _
    rw [hx]
    decide
  have hk₂ : C.kind f₀.1 ≠ .glued := by
    rw [hd₀, hx']
    decide
  have hsign₁ : σ (outerPoint hB b₁) ≠ σ (innerPoint hB c) := by
    rw [hσdef, vo, vi]
    show xor (s c) (decide ((1 : ℕ) = 1)) ≠ s c
    cases s c <;> simp
  have hsign₂ : σ (outerPoint hB f₀) ≠ σ (innerPoint hB c') := by
    rw [hσdef, vo, vi, hsgn]
    show xor (s c) (decide (f₀.2.1 = 1)) ≠ s c
    rw [hv₀]
    cases s c <;> simp
  have hreg : ¬ C.SameRegion b₁.1 f₀.1 := by
    rw [hd₀]
    exact hC.bridgeless x
  set W₁ := band hb₁ with hW₁def
  have hW₁s : W₁.IsCoorientation σ := isCoorientation_band hUs hb₁ hsign₁
  have hnot := not_flagSetoid_beside hB c b₁
  have hcost₁ : W₁.cost ≤ P.cost + (bigon hx hx').crossings :=
    (cost_band_le_of_not_connected hb₁ hk₁ hnot).trans
      ((cost_beside hB).trans (congrArg (P.cost + ·) (cost_bigon hx hx'))).le
  have hbq : ∀ a b, (bigon hx hx').SameCurve a b := fun a b =>
    (sameCurve_bigon hx hx' a).symm.trans (sameCurve_bigon hx hx' b)
  obtain ⟨-, hkeep⟩ := sameCurve_band_of_not hb₁ hk₁ fun e => hnot e.joined
  have hsame₁ : W₁.SameCurve (outerPoint hB f₀) (innerPoint hB c') :=
    (hkeep (sameCurve_outerPoint hB (hbq f₀ b₁))).trans ((sameCurve_band_self hb₁ hk₁).trans
      (hkeep (sameCurve_innerPoint hB hsame)))
  have hb₂ : W₁.IsBandable (outerPoint hB f₀) (innerPoint hB c') :=
    hb₁.band hk₁ hk₂ hb₂'.facing hreg
  have hn₁ : ¬ C.IsNull (W₁.signedCount σ) := by
    rw [show W₁.signedCount σ = U.signedCount σ from rfl,
      show U.signedCount σ = _ from signedCount_beside hB s (bigonSign x (s c)),
      signedCount_bigon, add_zero]
    exact hn
  have hout : ∀ z : Point U.count, C.SameRegion f₀.1 z.1 → W₁.arc z = U.arc z := fun z hz =>
    band_arc_of_not_sameRegion hb₁ hk₁ fun e => hreg (e.trans hz.symm)
  have ha₂ : W₁.arc (outerPoint hB f₀) =
      outerPoint hB ((bigon hx hx').flipPoint b₁) := by
    rw [hout (outerPoint hB f₀) (Perm.SameCycle.refl _ _)]
    exact (besideArc_outerPoint hB f₀).trans
      (congrArg _ (arc_flipPoint_bigonPoint hx hx'))
  have hcross := crossings_bigon_le_two hx hx'
  have hdis := h.not_joined_band hW₁s hn₁ (by omega) hb₂ hk₂ hsame₁ hsign₂
  have hW₁conn := joined_band_beside hB h.isConnected hbq hb₁ hk₁
  set W₂ := band hb₂ with hW₂def
  set q₂ : Point W₂.count := outerPoint hB f₀ with hq₂def
  set a₂ : Point W₂.count := W₁.arc q₂ with ha₂def
  have hsplit : ∀ z, W₂.Joined q₂ z ∨ W₂.Joined a₂ z := fun z =>
    joined_band_or hb₂ hk₂ (Setoid.trans' _ (Setoid.symm' _ (hW₁conn _)) (hW₁conn z))
  have hio : ∀ (b : Point (bigon hx hx').count) (a : Point P.count),
      (outerPoint hB b : Point W₂.count) ≠ innerPoint hB a := fun b a e =>
    Sum.inr_ne_inl ((besideEquiv hB).injective e)
  set o₀ : Point W₂.count := outerPoint hB (bigonPoint hx hx' 0) with ho₀def
  set o₁ : Point W₂.count := outerPoint hB b₁ with ho₁def
  have hf₀ : W₂.flipPoint o₀ = q₂ := (flipPoint_beside hB).2 _
  have hf₁ : W₂.flipPoint o₁ = a₂ := ((flipPoint_beside hB).2 b₁).trans ha₂.symm
  have hs₀ : W₂.SameCurve o₀ q₂ := hf₀ ▸ W₂.sameCurve_flipPoint o₀
  have hs₁ : W₂.SameCurve o₁ a₂ := hf₁ ▸ W₂.sameCurve_flipPoint o₁
  obtain ⟨v₁, -, v₃, -⟩ := band_arc_apply hb₂ hk₂
  refine ⟨W₂, σ, innerPoint hB, o₀, o₁, c', P.arc c', fun e => rfl,
    isCoorientation_band hW₁s hb₂ hsign₂, hn₁, ?_,
    ⟨fun z => rfl, (flipPoint_beside hB).1, ⟨rfl, rfl⟩, fun z => ⟨hio _ _, ?_, hio _ _, ?_⟩⟩,
    ⟨⟨fun e => hdis ?_, fun z => (hsplit z).imp (Setoid.trans' _ hs₀.joined)
      (Setoid.trans' _ hs₁.joined)⟩, ?_, ?_⟩, fun z hz => ?_⟩
  · have e₁ : W₂.cost ≤ W₁.cost := cost_band_le_of_sameCurve hW₁s hb₂ hsame₁ hsign₂
    have e₂ := crossings_bigon hx hx'
    omega
  · rw [hf₀]
    exact hio _ _
  · rw [hf₁, ha₂]
    exact hio _ _
  · exact Setoid.trans' _ (Setoid.symm' _ hs₀.joined) (Setoid.trans' _ e hs₁.joined)
  · refine (hs₀.trans ?_).joined
    have := W₂.sameCurve_arc q₂
    rwa [v₁] at this
  · refine (hs₁.trans ?_).joined
    have := W₂.sameCurve_arc a₂
    rwa [v₃, hout (innerPoint hB c') hb₂.facing.sameRegion,
      show U.arc (innerPoint hB c') = _ from besideArc_innerPoint hB c'] at this
  · exact ((sameCurve_band_cases hb₂ hk₂ (hsame₁.trans (hkeep (sameCurve_innerPoint hB
      (hsame.symm.trans hz))))).elim Or.inl And.right).imp (hs₀.trans ·) (hs₁.trans ·)

open Classical in
/-- **The rest of a small part is least**, and the small part has four points. -/
theorem IsLeastSurface.isLeastSurface_rest (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {x : Fin C.size} (hx : C.kind x = .lake) (hx' : C.kind (C.flip x) = .lake) {W : C.Pattern}
    (hcount : ∀ e, W.count e = P.count e + bigonCount x e)
    {σ : Point W.count → Bool} (hσ : W.IsCoorientation σ)
    (hcost : W.cost ≤ P.cost + (if C.mark x then 2 else 0)) {K : Point W.count → Prop}
    (hK : W.IsPartition K)
    (hn : ¬ C.IsNull ((part hK.compl).signedCount (σ ∘ oldPoint fun p => ¬ K p)))
    {o w : Point W.count} (ho : o.1 = x) (hKo : K o) (hKw : K w) (h₁ : o ≠ w)
    (h₂ : W.flipPoint o ≠ w) :
    (part hK.compl).IsLeastSurface ∧
      ∀ z, K z → z = o ∨ z = W.flipPoint o ∨ z = w ∨ z = W.flipPoint w := by
  let O := part hK
  let R := part hK.compl
  have hsum : ∀ e, P.count e + bigonCount x e = R.count e + O.count e := fun e => by
    rw [← hcount, count_eq_add (keep := K) e, Nat.add_comm]
    rfl
  obtain ⟨o', hoo, -⟩ := crosses_part hK hKo
  have ho' : o'.1 = x := (congrArg Sigma.fst hoo).trans ho
  have hOx : 1 ≤ O.count x := ho' ▸ o'.2.pos
  -- the costs
  have hO : (if C.mark x then 2 else 0 : ℤ) ≤ O.cost := by
    split_ifs with hm
    · exact hC.two_le_cost O o' (ho'.symm ▸ hm) (ho'.symm ▸ hx)
    · exact O.cost_nonneg
  have hcostR : R.cost ≤ P.cost := by
    have e := cost_eq_add hK
    change W.cost = O.cost + R.cost at e
    omega
  -- the weights
  have hfour : ∀ e, C.kind e = .glued → bigonCount x e = 0 := fun e he => if_neg fun hh => by
    rcases hh with rfl | rfl
    · rw [hx] at he; exact absurd he (by decide)
    · rw [hx'] at he; exact absurd he (by decide)
  have hB4 : ∑ e, bigonCount x e = 4 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x, C.flip x} : Finset (Fin C.size)))
      fun e _ he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        exact if_neg he, Finset.sum_pair (C.flip_ne x).symm]
    simp [bigonCount]
  have hsums : ∀ (q : Fin C.size → Prop) [DecidablePred q],
      ∑ e with q e, P.count e + ∑ e with q e, bigonCount x e =
        ∑ e with q e, R.count e + ∑ e with q e, O.count e := fun q _ => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => hsum e
  have hsum' : ∑ e, P.count e + ∑ e, bigonCount x e = ∑ e, R.count e + ∑ e, O.count e := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => hsum e
  have hb := hsums C.IsBridge
  have hg := hsums fun e => C.kind e = .glued
  rw [Finset.sum_eq_zero fun e he => hfour e (Finset.mem_filter.1 he).2.1, add_zero] at hb
  rw [Finset.sum_eq_zero fun e he => hfour e (Finset.mem_filter.1 he).2, add_zero] at hg
  -- the four points of the small part
  let four : Finset (Point W.count) := {o, W.flipPoint o, w, W.flipPoint w}
  have hfour_card : four.card = 4 := by
    have n₂ : o ≠ W.flipPoint w := fun e => h₂ (by rw [e, W.flipPoint_flipPoint])
    have n₄ : W.flipPoint o ≠ W.flipPoint w := fun e => h₁ (W.flipPoint.injective e)
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm (W.flipPoint_ne o), h₁, n₂]),
      Finset.card_insert_of_notMem (by simp [h₂, n₄]),
      Finset.card_pair (W.flipPoint_ne w).symm]
  have hfour_sub : four ⊆ Finset.univ.filter K := by
    intro z hz
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl
    exacts [hKo, (hK.flip _).2 hKo, hKw, (hK.flip _).2 hKw]
  have hcardK : (Finset.univ.filter K).card = ∑ e, O.count e := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr (partEquiv K)]
    simp [Point, O]
    rfl
  have hge : 4 ≤ ∑ e, O.count e := by
    rw [← hcardK, ← hfour_card]
    exact Finset.card_le_card hfour_sub
  have hw := weights_le_of_sums (P := P) (Q := R) (by omega) (by omega) (by omega)
  have hrank : R.rank ≤ P.rank := by
    have := R.cost_nonneg
    rcases hcostR.lt_or_eq with hlt | heq
    · exact (rank_lt_of_cost_lt hlt).le
    · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨by rw [heq], hw⟩)
  have hRs : R.IsCoorientation (σ ∘ oldPoint fun p => ¬ K p) := hσ.part hK.compl
  have htot : ∑ e, O.count e ≤ 4 := by
    by_contra hgt
    exact h.false_of_rank_lt hRs hn (rank_lt_of_weights_lt hcostR
      (weights_lt_of_sums (by omega) (by omega) (by omega)))
  refine ⟨⟨⟨_, hRs, hn⟩, fun Q t ht hn => hrank.trans (h.2 Q t ht hn)⟩, fun z hz => ?_⟩
  have : z ∈ four := by
    rw [Finset.eq_of_subset_of_card_le hfour_sub (by omega)]
    simp [hz]
  simpa [four] using this

/-- A part of four points through both lakes at a seam runs along a seam between them. -/
theorem exists_seam_of_four (hC : C.IsBridgeless) {x : Fin C.size} {W : C.Pattern}
    {K : Point W.count → Prop} (hK : W.IsPartition K) {o w : Point W.count} (ho : o.1 = x)
    (hKo : K o) (honly : ∀ z, K z → z = o ∨ z = W.flipPoint o ∨ z = w ∨ z = W.flipPoint w) :
    ∃ u, C.SameRegion x u ∧ C.SameRegion (C.rot x) (C.flip u) ∧
      (u = w.1 ∨ C.flip u = w.1) := by
  have hrot : C.SameRegion (C.rot x) (C.flip x) := (sameRegion_flip_rot x).symm
  have hfo : (W.flipPoint o).1 = C.flip x := by rw [fst_flipPoint, ho]
  have hfw : (W.flipPoint w).1 = C.flip w.1 := W.fst_flipPoint w
  have hra : C.SameRegion x (W.arc o).1 := ho ▸ W.sameRegion_arc o
  have hrb : C.SameRegion (C.flip x) (W.arc (W.flipPoint o)).1 :=
    hfo ▸ W.sameRegion_arc (W.flipPoint o)
  have na₂ : W.arc o ≠ W.flipPoint o := fun e => hC x (by rw [e, hfo] at hra; exact hra)
  have nb₂ : W.arc (W.flipPoint o) ≠ o := fun e => hC x (by rw [e, ho] at hrb; exact hrb.symm)
  rcases ((honly _ ((hK.arc o).2 hKo)).resolve_left (W.arc_ne o)).resolve_left na₂ with ea | ea <;>
    rcases ((honly _ ((hK.arc _).2 ((hK.flip o).2 hKo))).resolve_left nb₂).resolve_left
      (W.arc_ne _) with eb | eb
  · exact absurd (W.arc.injective (ea.trans eb.symm)) (W.flipPoint_ne o).symm
  · refine ⟨w.1, ?_, hrot.trans ?_, Or.inl rfl⟩
    · rw [ea] at hra; exact hra
    · rw [eb, hfw] at hrb; exact hrb
  · refine ⟨C.flip w.1, ?_, hrot.trans ?_, Or.inr (C.flip_flip _)⟩
    · rw [ea, hfw] at hra; exact hra
    · rw [eb] at hrb; rw [C.flip_flip]; exact hrb
  · exact absurd (W.arc.injective (ea.trans eb.symm)) (W.flipPoint_ne o).symm

/-- **A least surface compressed across a seam.** -/
theorem IsLeastSurface.exists_compress (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    {x : Fin C.size} (hx : C.kind x = .lake) (hx' : C.kind (C.flip x) = .lake)
    {c c' : Point P.count} (hc : P.IsFirst x c) (hc' : P.IsFirst (C.rot x) c')
    (hsame : P.SameCurve c c') :
    ∃ (Q : C.Pattern) (r : Point Q.count) (u : Fin C.size), Q.IsLeastSurface ∧
      C.SameRegion x u ∧ C.SameRegion (C.rot x) (C.flip u) ∧ Q.Crosses r x ∧
      ∀ z : Point P.count, P.SameCurve c z → z.1 ≠ u → z.1 ≠ C.flip u → Q.Crosses r z.1 := by
  classical
  obtain ⟨W, σ, ι, o₀, o₁, w₀, w₁, hcount, hσ, hn, hcost, ⟨hι, hιf, ⟨ho₀, ho₁⟩, hne⟩,
    ⟨⟨hdis, hsplit⟩, hw₀, hw₁⟩, hcurve⟩ := h.exists_split_bigon hC hx hx' hc hc' hsame
  let F := W.Joined
  have hclass : ∀ o : Point W.count, W.IsPartition (F o) := isPartition_joined
  -- either point on the seam may be that of the small part
  have key : ∀ (o o' : Point W.count) (w : Point P.count), o.1 = x → o'.1 = x → ¬ F o o' →
      o ≠ ι w → W.flipPoint o ≠ ι w → (∀ z, o ≠ ι z ∧ W.flipPoint o ≠ ι z) → F o (ι w) →
      (∀ z, P.SameCurve c z → ¬ F o (ι z) → W.SameCurve o' (ι z)) →
      ∀ hp : W.IsPartition fun z => ¬ F o z,
        ¬ C.IsNull ((part hp).signedCount (σ ∘ oldPoint fun z => ¬ F o z)) →
      ∃ (Q : C.Pattern) (r : Point Q.count) (u : Fin C.size), Q.IsLeastSurface ∧
        C.SameRegion x u ∧ C.SameRegion (C.rot x) (C.flip u) ∧ Q.Crosses r x ∧
        ∀ z : Point P.count, P.SameCurve c z → z.1 ≠ u → z.1 ≠ C.flip u →
          Q.Crosses r z.1 := by
    intro o o' w ho ho' hoo h₁ h₂ hno hw hrest hp hnull
    obtain ⟨hleast, honly⟩ := h.isLeastSurface_rest hC hx hx' hcount hσ hcost (hclass o) hnull
      ho (Setoid.refl' F o) hw h₁ h₂
    obtain ⟨u, hu, hu', huw⟩ := exists_seam_of_four hC.bridgeless (hclass o) ho
      (Setoid.refl' F o) honly
    obtain ⟨r, hr, hrx⟩ := crosses_part (hclass o).compl (x := o') hoo
    refine ⟨_, r, u, hleast, hu, hu', ho' ▸ hrx, fun z hz hzu hzu' => ?_⟩
    have hw' : z.1 ≠ w.1 ∧ z.1 ≠ C.flip w.1 := by
      rcases huw with e | e
      · exact ⟨fun e' => hzu (e'.trans ((hι w).symm.trans e.symm)),
          fun e' => hzu' (e'.trans (congrArg C.flip ((hι w).symm.trans e.symm)))⟩
      · refine ⟨fun e' => hzu' (e'.trans ((hι w).symm.trans e.symm)), fun e' => hzu (e'.trans ?_)⟩
        rw [← (hι w), ← e, C.flip_flip]
    have hzK : ¬ F o (ι z) := fun e => by
      rcases honly _ e with e' | e' | e' | e'
      · exact (hno z).1 e'.symm
      · exact (hno z).2 e'.symm
      · exact hw'.1 (by rw [← hι z, e', hι])
      · exact hw'.2 (by rw [← hι z, e', hιf, hι, fst_flipPoint])
    obtain ⟨⟨vd, vi⟩, hv, -⟩ := crosses_part (hclass o).compl (x := ι z) hzK
    have hvd : vd = z.1 := (congrArg Sigma.fst hv : _).trans (hι z)
    subst hvd
    exact ⟨vi, (sameCurve_part_iff (hclass o).compl).2 (by rw [hr, hv]; exact hrest z hz hzK)⟩
  rcases not_isNull_part_or hn (hclass o₀) with hnull | hnull
  · -- the part of the other point on the seam is small
    have hcompl : (fun z => ¬ F o₁ z) = fun z => F o₀ z := funext fun z => propext
      ⟨fun e => (hsplit z).resolve_right e,
        fun e e' => hdis (Setoid.trans' F e (Setoid.symm' F e'))⟩
    refine key o₁ o₀ w₁ ho₁ ho₀ (fun e => hdis (Setoid.symm' F e)) (hne w₁).2.2.1 (hne w₁).2.2.2
      (fun z => ⟨(hne z).2.2.1, (hne z).2.2.2⟩) hw₁ (fun z hz hzK => ?_) (hclass o₁).compl ?_
    · exact (hcurve z hz).resolve_right fun e => hzK e.joined
    · revert hnull
      generalize (hclass o₁).compl = hp
      generalize hclass o₀ = hp'
      revert hp hp'
      rw [hcompl]
      exact fun _ _ e => e
  · exact key o₀ o₁ w₀ ho₀ ho₁ hdis (hne w₀).1 (hne w₀).2.1
      (fun z => ⟨(hne z).1, (hne z).2.1⟩) hw₀
      (fun z hz hzK => (hcurve z hz).resolve_left fun e => hzK e.joined)
      (hclass o₀).compl hnull

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
