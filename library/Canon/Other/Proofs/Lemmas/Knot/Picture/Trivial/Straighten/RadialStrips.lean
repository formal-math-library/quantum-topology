import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LegPicture

/-!
# A picture of legs as iterated strips

The code of a picture of legs over the outer disc is, up to isomorphism, that over the inner disc
with one block strip of one crossing attached for each meeting of the table, from the innermost
on. The strips depend on the table alone.

## Main definitions

* `Canon.VirtualTangleDiagram.IsBlockStrip`: a strip with one crossing in a block;
* `Canon.VirtualTangleDiagram.IsStripChain`: strips attached one after another.

## Main results

* `Canon.LegTable.IsSimple.exists_isStripChain`.
-/

noncomputable section

open Set Real

namespace Canon

open ArcCode

namespace VirtualTangleDiagram

variable {m : ℕ}

/-- A strip whose strands run straight but for one crossing of two neighbours. -/
def IsBlockStrip (B : VirtualTangleDiagram (m + m)) : Prop :=
  ∃ (a : ℕ) (h : a + 2 ≤ m) (r : Fin 4) (p : Bool) (u : Fin (m + m) → Bool)
    (hb : (block h).IsDirected (fun _ => (stripCrossing r p).isInward) u),
    B = (block h).orientedFill hb (fun _ => stripCrossing r p) fun _ => rfl

/-- The last code comes from the first by attaching the strips of the list in turn, the first of
them innermost, through planar codes. -/
inductive IsStripChain :
    VirtualTangleDiagram m → List (VirtualTangleDiagram (m + m)) → VirtualTangleDiagram m → Prop
  | nil {D D' : VirtualTangleDiagram m} (h : D'.IsIso D) : IsStripChain D [] D'
  | cons {D D₁ D' : VirtualTangleDiagram m} {B : VirtualTangleDiagram (m + m)}
      {Bs : List (VirtualTangleDiagram (m + m))} (h : D₁.IsStripStep D B) (hD₁ : D₁.IsPlanar)
      (hs : IsStripChain D₁ Bs D') : IsStripChain D (B :: Bs) D'

end VirtualTangleDiagram

namespace LegTable

variable {n : ℕ} (T : LegTable n)

private theorem isInward_slots (b ox oy : Bool) (c : Fin 2) :
    (crossingTangle (if b then ox != oy else ox == oy)).isInward
        (stripSlot (if b then (if ox then 2 else 0) else (if oy then 1 else 3)) (outerEnd c)) =
      !(![ox, oy] c) ∧
    (crossingTangle (if b then ox != oy else ox == oy)).isInward
        (stripSlot (if b then (if ox then 2 else 0) else (if oy then 1 else 3)) (innerEnd c)) =
      ![oy, ox] c := by
  revert b ox oy c
  decide

end LegTable

namespace Link.IsLegPicture

variable {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {n : ℕ} {T : LegTable n}
  {comp : Fin n → Fin L.numComponents} {τ : Fin n → ℝ → ℝ} {u v w : ℝ}

theorem radiusAt_le (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (h : u ≤ v) :
    radiusAt ρ₀ ρ₁ u ≤ radiusAt ρ₀ ρ₁ v :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (H.radiusAt_lt e).le

/-- A point over the annulus between two levels is on a leg at a level between them. -/
theorem exists_level (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {i : Fin L.numComponents} {s : ℝ}
    (h₁ : radiusAt ρ₀ ρ₁ u ^ 2 ≤ L.sqDist c i s) (h₂ : L.sqDist c i s ≤ radiusAt ρ₀ ρ₁ v ^ 2) :
    ∃ k, ∃ x ∈ Icc u v, L.curve i s = L.curve (comp k) (τ k x) := by
  have h₀ : ρ₀ = radiusAt ρ₀ ρ₁ 0 := by simp [radiusAt]
  have h₁' : ρ₁ = radiusAt ρ₀ ρ₁ 1 := by simp [radiusAt]
  obtain ⟨k, x, hx, he⟩ := H.cover i s
    ((pow_le_pow_left₀ H.pos.le (h₀.le.trans (H.radiusAt_le hu.1)) 2).trans h₁)
    (h₂.trans (pow_le_pow_left₀ (H.radiusAt_pos hv).le ((H.radiusAt_le hv.2).trans h₁'.ge) 2))
  have hd : L.sqDist c i s = radiusAt ρ₀ ρ₁ x ^ 2 := by
    rw [← H.sqDist_eq hx k]
    simp only [sqDist, Link.shadow, he]
  rw [hd] at h₁ h₂
  refine ⟨k, x, ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩, he⟩
  · exact h₁.not_gt (pow_lt_pow_left₀ (H.radiusAt_lt h) (H.radiusAt_pos hx).le two_ne_zero)
  · exact h₂.not_gt (pow_lt_pow_left₀ (H.radiusAt_lt h) (H.radiusAt_pos hv).le two_ne_zero)

/-- Without meetings between two levels the codes over the two discs are the same. -/
theorem isIso_of_no_meeting (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hL : L.IsGeneric)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u < v)
    (hno : ∀ x ∈ Icc u v, ¬T.IsMeetingLevel x) {D D' : VirtualTangleDiagram n}
    {point : Fin D.numCrossings → ℝ × ℝ} {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {point' : Fin D'.numCrossings → ℝ × ℝ} {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
    {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} (hD : D.IsPlanar)
    (hin : L.IsTangleIn c (radiusAt ρ₀ ρ₁ u) D point ends (H.ends u) circle)
    (hin' : L.IsTangleIn c (radiusAt ρ₀ ρ₁ v) D' point' ends' (H.ends v) circle') :
    D'.IsIso D := by
  have hσ := T.order_eq_of_forall huv.le hno
  refine Link.isIso_of_straight_annulus hL (H.radiusAt_pos hu) (H.radiusAt_lt huv)
    (H.isRimList hu (hno u (left_mem_Icc.2 huv.le)))
    (H.isRimList hv (hno v (right_mem_Icc.2 huv.le))) (fun i j s t hs he => ?_) (fun i => ?_)
    (fun j => ?_) hD hin hin'
  · obtain ⟨k, x, hx, hc⟩ := H.exists_level hu hv (le_of_not_ge hs.2) hs.1.le
    obtain ⟨l, y, hy, hc'⟩ :=
      H.exists_level hu hv (le_of_not_ge (he ▸ hs).2) (he ▸ hs).1.le
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
    obtain ⟨rfl, hang⟩ := H.eq_of_shadow_eq (k := k) (l := l) hxI
      ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩ (by simp only [Link.shadow] at he ⊢; rwa [← hc, ← hc'])
    by_cases hkl : k = l
    · rw [hc, hc', hkl]
    · exact absurd ⟨k, l, hkl, hang⟩ (hno x hx)
  · obtain ⟨s, hs⟩ := H.exists_notMem i
    refine ⟨s, fun hmem => hs ?_⟩
    obtain ⟨k, x, hx, hc⟩ := H.exists_level hu hv (le_of_not_ge hmem.2) hmem.1.le
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
    have hd : L.sqDist c i s = radiusAt ρ₀ ρ₁ x ^ 2 := by
      rw [← H.sqDist_eq hxI k]
      simp only [Link.sqDist, Link.shadow, hc]
    refine ⟨hd ▸ pow_le_pow_left₀ H.pos.le ?_ 2,
      hd ▸ pow_le_pow_left₀ (H.radiusAt_pos hxI).le ?_ 2⟩
    · simpa [radiusAt] using H.radiusAt_le hxI.1
    · simpa [radiusAt] using H.radiusAt_le hxI.2
  · have hpos : ∀ x ∈ Ioo u v, L.shadow (comp (T.order v j)) (τ (T.order v j) x) ∈
        openRoundDisc c (radiusAt ρ₀ ρ₁ v) \ roundDisc c (radiusAt ρ₀ ρ₁ u) := by
      intro x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩
      have hd := H.sqDist_eq hxI (T.order v j)
      exact ⟨hd.trans_lt (pow_lt_pow_left₀ (H.radiusAt_lt hx.2) (H.radiusAt_pos hxI).le
        two_ne_zero), fun h => (pow_lt_pow_left₀ (H.radiusAt_lt hx.1) (H.radiusAt_pos hu).le
          two_ne_zero).not_ge (hd.symm.trans_le h)⟩
    have hrun := H.runsThrough hu.1 huv hv.2 (T.order v j)
      (fun h => h.2 (H.sqDist_eq hu _).le) (fun h => h.1.ne (H.sqDist_eq hv _)) hpos
    simp only [Link.IsLegPicture.ends, hσ]
    refine ⟨(Bool.not_not _).symm, fun hb => ?_, fun hb => ?_⟩
    · simp only [Bool.not_eq_true'] at hb
      simpa [hb] using hrun
    · change T.out _ = true at hb
      simpa [hb] using hrun

end Link.IsLegPicture

namespace LegTable

variable {n : ℕ} {T : LegTable n} {u v w : ℝ}

open Link.IsLegPicture (radiusAt)

/-- Between two levels with one meeting the codes differ by a block strip that the table
determines. -/
theorem IsSimple.exists_isStripStep (h : T.IsSimple) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Ioo u v)
    (hone : ∀ x ∈ Icc u v, T.IsMeetingLevel x ↔ x = w) :
    ∃ B : VirtualTangleDiagram (n + n), B.IsBlockStrip ∧
      ∀ {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {comp : Fin n → Fin L.numComponents}
        {τ : Fin n → ℝ → ℝ} (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ), L.IsGeneric →
      ∀ {D D' : VirtualTangleDiagram n} {point : Fin D.numCrossings → ℝ × ℝ}
        {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
        {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
        {point' : Fin D'.numCrossings → ℝ × ℝ}
        {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
        {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))},
        D.IsPlanar → L.IsTangleIn c (radiusAt ρ₀ ρ₁ u) D point ends (H.ends u) circle →
        L.IsTangleIn c (radiusAt ρ₀ ρ₁ v) D' point' ends' (H.ends v) circle' →
          D'.IsStripStep D B := by
  have huv : u < v := hw.1.trans hw.2
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_lt hw.1, hw.2.trans_le hv.2⟩
  obtain ⟨a, ha, he, hord⟩ := h.exists_order_swap hu hv hw hone
  set x := T.order v ⟨a, by omega⟩ with hx
  set y := T.order v ⟨a + 1, by omega⟩ with hy
  have hxy : x ≠ y := (T.order v).injective.ne (Fin.ne_of_val_ne (by simp))
  have hblock : ∀ b : Fin 2, T.order v (blockIndex ha b) = ![x, y] b ∧
      T.order u (blockIndex ha b) = ![y, x] b := fun b => by
    rw [hord, Equiv.trans_apply]
    have h0 : blockIndex ha (0 : Fin 2) = ⟨a, by omega⟩ := Fin.ext (by simp [blockIndex])
    have h1 : blockIndex ha (1 : Fin 2) = ⟨a + 1, by omega⟩ := Fin.ext (by simp [blockIndex])
    fin_cases b
    · simp only [Fin.zero_eta, h0, Equiv.swap_apply_left]
      exact ⟨rfl, rfl⟩
    · simp only [Fin.mk_one, h1, Equiv.swap_apply_right]
      exact ⟨rfl, rfl⟩
  have hfix : ∀ j, (∀ b : Fin 2, j ≠ blockIndex ha b) → T.order u j = T.order v j := fun j hj => by
    rw [hord, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => hj 0 (e.trans (Fin.ext (by simp [blockIndex])))
    · exact fun e => hj 1 (e.trans (Fin.ext (by simp [blockIndex])))
  have hvec : ∀ b : Fin 2, T.out (![x, y] b) = ![T.out x, T.out y] b ∧
      T.out (![y, x] b) = ![T.out y, T.out x] b := fun b => by fin_cases b <;> exact ⟨rfl, rfl⟩
  set r := T.crossingSlot x y with hr
  set p := T.crossingSign x y with hp
  have hin : ∀ b : Fin 2,
      (crossingTangle p).isInward (stripSlot r (outerEnd b)) = !T.out (![x, y] b) ∧
      (crossingTangle p).isInward (stripSlot r (innerEnd b)) = T.out (![y, x] b) := fun b => by
    rw [(hvec b).1, (hvec b).2]
    exact isInward_slots (T.below x y) (T.out x) (T.out y) b
  set dirs := stripDirs (fun j => !T.out (T.order u j)) (fun j => !T.out (T.order v j)) with hdirs
  have hb : (block ha).IsDirected
      (fun _ => (VirtualTangleDiagram.stripCrossing r p).isInward) dirs := by
    refine isDirected_block_of (fun b => ?_) (fun b => ?_) fun j hj => ?_
    · rw [isInward_stripCrossing, (hin b).1, hdirs, stripDirs, endCases_outerEnd, (hblock b).1]
    · rw [isInward_stripCrossing, (hin b).2, hdirs, stripDirs, endCases_innerEnd, Bool.not_not,
        (hblock b).2]
    · rw [hdirs, stripDirs, endCases_outerEnd, endCases_innerEnd, hfix j hj]
  refine ⟨_, ⟨a, ha, r, p, dirs, hb, rfl⟩, ?_⟩
  intro L c α ρ₀ ρ₁ comp τ H hL D D' point ends circle point' ends' circle' hD hDin hDin'
  have hwI' := Ioo_subset_Icc_self hwI
  have hmeet : ∀ k l, k ≠ l → ∀ z ∈ Icc u v, T.angle z k = T.angle z l →
      z = w ∧ ((k = x ∧ l = y) ∨ (k = y ∧ l = x)) := fun k l hkl z hz hang => by
    obtain rfl := (hone z hz).1 ⟨k, l, hkl, hang⟩
    refine ⟨rfl, ?_⟩
    rcases h.unique z hwI' k l x y hkl hxy hang he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [.inl ⟨h₁, h₂⟩, .inr ⟨h₁, h₂⟩]
  set P := circlePlanePoint c (radiusAt ρ₀ ρ₁ w) (T.angle w x) with hP
  have hshadow : ∀ b : Fin 2, L.shadow (comp (![x, y] b)) (τ (![x, y] b) w) = P := fun b => by
    rw [H.shadow_eq _ w hwI']
    fin_cases b
    · rfl
    · exact congrArg (circlePlanePoint c (radiusAt ρ₀ ρ₁ w)) he.symm
  let Pos : Fin n → EuclideanSpace ℝ (Fin 3) := fun k => L.curve (comp k) (τ k w)
  let lo := if T.below x y then x else y
  let up := if T.below x y then y else x
  let eP : Fin 4 → PictureEnd := ![(Pos lo, false), (Pos up, p), (Pos lo, true), (Pos up, !p)]
  have hslot : ∀ b : Fin 2,
      eP (stripSlot r (outerEnd b)) = (Pos (![x, y] b), T.out (![x, y] b)) ∧
      eP (stripSlot r (innerEnd b)) = (Pos (![y, x] b), !T.out (![y, x] b)) := fun b => by
    simp only [eP, lo, up, hr, hp, crossingSlot, crossingSign]
    cases hB : T.below x y <;> cases hox : T.out x <;> cases hoy : T.out y <;> fin_cases b <;>
      refine ⟨?_, ?_⟩ <;> simp [stripSlot, outerEnd, innerEnd, hox, hoy]
  -- the slot list
  have hlist : L.IsSlotList P eP := by
    obtain ⟨dx, hdx, hvx⟩ := H.exists_velocity hwI x
    obtain ⟨dy, hdy, hvy⟩ := H.exists_velocity hwI y
    have hS : 0 < deriv smoothTransition w :=
      deriv_smoothTransition_pos hwI.1 hwI.2
    have hR := H.radiusAt_pos hwI'
    have hρ := sub_pos.2 H.lt
    have hgrow : 0 < (T.outer y - T.inner y) - (T.outer x - T.inner x) := by
      have hmv := T.strictMono_order fun hm => hw.2.ne' ((hone v (right_mem_Icc.2 huv.le)).1 hm)
      have hlt : T.angle v x < T.angle v y := hmv (show (⟨a, by omega⟩ : Fin n) < ⟨a + 1, by omega⟩
        from Fin.lt_def.2 (by simp))
      have hSlt := sub_pos.2 (smoothTransition_strictMonoOn hwI' hv hw.2)
      have he' := he
      simp only [angle_eq] at hlt he'
      by_contra! hle
      nlinarith
    have hcross : Link.planeCross (deriv (L.shadow (comp x)) (τ x w))
        (deriv (L.shadow (comp y)) (τ y w)) =
          dx * dy * (radiusAt ρ₀ ρ₁ w * ((ρ₁ - ρ₀) * deriv smoothTransition w *
            ((T.outer y - T.inner y) - (T.outer x - T.inner x)))) := by
      rw [hvx, hvy, ← he]
      have := planeCross_radial (radiusAt ρ₀ ρ₁ w) (T.angle w x) (ρ₁ - ρ₀)
        (deriv smoothTransition w * (T.outer x - T.inner x)) (ρ₁ - ρ₀)
        (deriv smoothTransition w * (T.outer y - T.inner y))
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
      linear_combination dx * dy * this
    have hK : 0 < radiusAt ρ₀ ρ₁ w * ((ρ₁ - ρ₀) * deriv smoothTransition w *
        ((T.outer y - T.inner y) - (T.outer x - T.inner x))) :=
      mul_pos hR (mul_pos (mul_pos hρ hS) hgrow)
    have hanti : Link.planeCross (deriv (L.shadow (comp y)) (τ y w))
        (deriv (L.shadow (comp x)) (τ x w)) = -Link.planeCross (deriv (L.shadow (comp x)) (τ x w))
          (deriv (L.shadow (comp y)) (τ y w)) := by
      simp only [Link.planeCross]; ring
    have hdd : dx * dy ≠ 0 := mul_ne_zero (by split_ifs at hdx <;> linarith)
      (by split_ifs at hdy <;> linarith)
    have hsgn : (T.out x == T.out y) = true ↔ 0 < dx * dy := by
      cases hox : T.out x <;> cases hoy : T.out y <;> simp [hox, hoy] at hdx hdy ⊢ <;>
        nlinarith
    have hhigh := H.higher x y hxy w hwI' he
    have hfib : ∀ i s, L.shadow i s = P → L.curve i s = Pos x ∨ L.curve i s = Pos y := by
      intro i s hs
      have hd : L.sqDist c i s = radiusAt ρ₀ ρ₁ w ^ 2 := by
        rw [Link.sqDist, hs]
        exact sqDist_circlePlanePoint c _ _
      obtain ⟨k, z, hz, hc⟩ := H.exists_level hwI' hwI' hd.ge hd.le
      obtain rfl : z = w := le_antisymm hz.2 hz.1
      have hks : L.shadow (comp k) (τ k z) = P := by
        simp only [Link.shadow] at hs ⊢
        rwa [← hc]
      have hang : T.angle z k = T.angle z x := (H.eq_of_shadow_eq (k := k) (l := x) hwI' hwI'
        (hks.trans (hshadow 0).symm)).2
      by_cases hk : k = x
      · exact .inl (by rw [hc, hk])
      · rcases (hmeet k x hk z (Ioo_subset_Icc_self hw) hang).2 with ⟨h₁, -⟩ | ⟨h₁, -⟩
        · exact absurd h₁ hk
        · exact .inr (by rw [hc, h₁])
    cases hB : T.below x y
    · simp only [hB, Bool.false_eq_true, if_false] at hhigh
      refine ⟨rfl, (comp x, τ x w), (comp y, τ y w), p, hshadow 0, hshadow 1, hhigh, ?_, ?_,
        fun i s hs => hfib i s hs, fun j => ?_⟩
      · rw [hcross]; exact mul_ne_zero hdd hK.ne'
      · rw [hcross, mul_pos_iff_of_pos_right hK, hp, crossingSign, hB]
        exact hsgn
      · simp only [eP, lo, up, hB, Bool.false_eq_true, if_false]; rfl
    · simp only [hB, if_true] at hhigh
      refine ⟨rfl, (comp y, τ y w), (comp x, τ x w), p, hshadow 1, hshadow 0, hhigh, ?_, ?_,
        fun i s hs => (hfib i s hs).symm, fun j => ?_⟩
      · rw [hanti, hcross]; exact neg_ne_zero.2 (mul_ne_zero hdd hK.ne')
      · rw [hanti, hcross, neg_pos, hp, crossingSign, hB, if_pos rfl, bne, Bool.not_eq_true',
          ← Bool.not_eq_true, hsgn]
        constructor
        · intro hle
          exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hle) hdd) hK
        · exact fun hneg hpos => (mul_pos hpos hK).not_gt hneg
      · simp only [eP, lo, up, hB, if_true]; rfl
  -- the annulus
  have hsqd : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      L.sqDist c (comp k) (τ k z) = radiusAt ρ₀ ρ₁ z ^ 2 := fun k z hz => H.sqDist_eq hz k
  have hPd : ((P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) = radiusAt ρ₀ ρ₁ w ^ 2 :=
    sqDist_circlePlanePoint c _ _
  set U := (annulusRegion c (radiusAt ρ₀ ρ₁ u) (radiusAt ρ₀ ρ₁ v) P).interior with hU
  have hmemU : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, L.shadow (comp k) (τ k z) ∈ U ↔
      z ∈ Ioo u v ∧ L.shadow (comp k) (τ k z) ≠ P := by
    intro k z hz
    have hmono : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        (radiusAt ρ₀ ρ₁ s ^ 2 < radiusAt ρ₀ ρ₁ t ^ 2 ↔ s < t) := fun {s t} hs ht =>
      ⟨fun h' => lt_of_not_ge fun hle =>
        h'.not_ge (pow_le_pow_left₀ (H.radiusAt_pos ht).le (H.radiusAt_le hle) 2),
      fun hst => pow_lt_pow_left₀ (H.radiusAt_lt hst) (H.radiusAt_pos hs).le two_ne_zero⟩
    refine ⟨fun hmem => ⟨⟨(hmono hu hz).1 ?_, (hmono hz hv).1 ((hsqd k z hz) ▸ hmem.1)⟩,
      fun e => hmem.2 (mem_iUnion.2 ⟨1, e⟩)⟩, fun ⟨hz', hne⟩ => ⟨?_, fun hcar => ?_⟩⟩
    · exact lt_of_not_ge fun hle => hmem.2 (mem_iUnion.2 ⟨0, (hsqd k z hz).trans_le hle⟩)
    · exact (hsqd k z hz).trans_lt ((hmono hz hv).2 hz'.2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hcar
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ((hmono hu hz).2 hz'.1).not_ge ((hsqd k z hz).symm.trans_le hi)
      · exact hne hi
  have hnot : ∀ k, ∀ z, z = u ∨ z = v → L.shadow (comp k) (τ k z) ∉ U := by
    rintro k z (rfl | rfl) hmem
    · exact lt_irrefl _ ((hmemU k z hu).1 hmem).1.1
    · exact lt_irrefl _ ((hmemU k z hv).1 hmem).1.2
  have hnotw : ∀ b : Fin 2, L.shadow (comp (![x, y] b)) (τ (![x, y] b) w) ∉ U := fun b hmem =>
    ((hmemU _ w hwI').1 hmem).2 (hshadow b)
  have hpass : ∀ k, ∀ z ∈ Ioo u v, z ≠ w → L.shadow (comp k) (τ k z) ∈ U := fun k z hz hne => by
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩
    refine (hmemU k z hzI).2 ⟨hz, fun e => hne ?_⟩
    exact (H.eq_of_shadow_eq (k := k) (l := x) hzI hwI' (e.trans (hshadow 0).symm)).1
  have hann : L.IsCrossingAnnulus c (radiusAt ρ₀ ρ₁ u) (radiusAt ρ₀ ρ₁ v) (H.ends u) (H.ends v)
      P eP ha r := by
    refine ⟨H.radiusAt_pos hu, H.radiusAt_lt huv,
      H.isRimList hu fun hm => hw.1.ne ((hone u (left_mem_Icc.2 huv.le)).1 hm),
      H.isRimList hv fun hm => hw.2.ne' ((hone v (right_mem_Icc.2 huv.le)).1 hm), hlist,
      ⟨hPd.trans_lt (pow_lt_pow_left₀ (H.radiusAt_lt hw.2) (H.radiusAt_pos hwI').le two_ne_zero),
        fun h' => (pow_lt_pow_left₀ (H.radiusAt_lt hw.1) (H.radiusAt_pos hu).le
          two_ne_zero).not_ge (hPd.symm.trans_le h')⟩,
      fun i j s t hs hst => ?_, fun i => ?_, fun b => ?_, fun b => ?_, fun j hj => ?_⟩
    · have hlev : ∀ {i s}, L.shadow i s ∈ U →
          ∃ k, ∃ z ∈ Icc u v, L.curve i s = L.curve (comp k) (τ k z) := fun {i s} hs =>
        H.exists_level hu hv (le_of_not_ge fun h => hs.2 (mem_iUnion.2 ⟨0, h⟩)) hs.1.le
      obtain ⟨k, z, hz, hc⟩ := hlev hs
      obtain ⟨l, z', hz', hc'⟩ := hlev (hst ▸ hs)
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      obtain ⟨rfl, hang⟩ := H.eq_of_shadow_eq (k := k) (l := l) hzI
        ⟨hu.1.trans hz'.1, hz'.2.trans hv.2⟩
        (by simp only [Link.shadow] at hst ⊢; rwa [← hc, ← hc'])
      by_cases hkl : k = l
      · rw [hc, hc', hkl]
      · obtain ⟨rfl, hk⟩ := hmeet k l hkl z hz hang
        refine absurd ?_ ((hmemU k z hzI).1 (by
          simp only [Link.shadow] at hs ⊢; rwa [← hc])).2
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [hshadow 0, hshadow 1]
    · obtain ⟨s, hs⟩ := H.exists_notMem i
      refine ⟨s, fun hmem => hs ?_⟩
      obtain ⟨k, z, hz, hc⟩ := H.exists_level hu hv
        (le_of_not_ge fun h => hmem.2 (mem_iUnion.2 ⟨0, h⟩)) hmem.1.le
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      have hd : L.sqDist c i s = radiusAt ρ₀ ρ₁ z ^ 2 := by
        rw [← H.sqDist_eq hzI k]
        simp only [Link.sqDist, Link.shadow, hc]
      exact ⟨hd ▸ pow_le_pow_left₀ H.pos.le (by simpa [radiusAt] using H.radiusAt_le hzI.1) 2,
        hd ▸ pow_le_pow_left₀ (H.radiusAt_pos hzI).le
          (by simpa [radiusAt] using H.radiusAt_le hzI.2) 2⟩
    · rw [(hslot b).1]
      have hrun := H.runsThrough hwI'.1 hw.2 hv.2 (![x, y] b) (hnotw b) (hnot _ v (.inr rfl))
        fun z hz => hpass _ z ⟨hw.1.trans hz.1, hz.2⟩ hz.1.ne'
      simp only [Link.IsLegPicture.ends, (hblock b).1]
      refine ⟨(Bool.not_not _).symm, fun hb' => ?_, fun hb' => ?_⟩
      · simp only [Bool.not_eq_true'] at hb'
        simp only [hb', Bool.false_eq_true, if_false] at hrun
        exact hrun
      · change T.out _ = true at hb'
        simp only [hb', if_true] at hrun
        exact hrun
    · rw [(hslot b).2]
      have hnotw' : L.shadow (comp (![y, x] b)) (τ (![y, x] b) w) ∉ U := by
        fin_cases b
        exacts [hnotw 1, hnotw 0]
      have hrun := H.runsThrough hu.1 hw.1 hwI'.2 (![y, x] b) (hnot _ u (.inl rfl)) hnotw'
        fun z hz => hpass _ z ⟨hz.1, hz.2.trans hw.2⟩ hz.2.ne
      simp only [Link.IsLegPicture.ends, (hblock b).2]
      refine ⟨rfl, fun hb' => ?_, fun hb' => ?_⟩
      · change T.out _ = true at hb'
        simp only [hb', if_true] at hrun
        exact hrun
      · simp only [Bool.not_eq_true'] at hb'
        simp only [hb', Bool.false_eq_true, if_false] at hrun
        exact hrun
    · have hk : T.order v j ≠ x ∧ T.order v j ≠ y :=
        ⟨fun e => hj 0 ((T.order v).injective (e.trans (hblock 0).1.symm)),
          fun e => hj 1 ((T.order v).injective (e.trans (hblock 1).1.symm))⟩
      have hrun := H.runsThrough hu.1 huv hv.2 (T.order v j) (hnot _ u (.inl rfl))
        (hnot _ v (.inr rfl)) fun z hz => by
          have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩
          refine (hmemU _ z hzI).2 ⟨hz, fun e => ?_⟩
          obtain ⟨rfl, hang⟩ := H.eq_of_shadow_eq (k := T.order v j) (l := x) hzI hwI'
            (e.trans (hshadow 0).symm)
          rcases (hmeet _ x hk.1 z (Ioo_subset_Icc_self hz) hang).2 with ⟨e', -⟩ | ⟨e', -⟩
          exacts [hk.1 e', hk.2 e']
      simp only [Link.IsLegPicture.ends, hfix j hj]
      refine ⟨(Bool.not_not _).symm, fun hb' => ?_, fun hb' => ?_⟩
      · simp only [Bool.not_eq_true'] at hb'
        simp only [hb', Bool.false_eq_true, if_false] at hrun
        exact hrun
      · change T.out _ = true at hb'
        simp only [hb', if_true] at hrun
        exact hrun
  obtain ⟨hb', hstep⟩ := hann.exists_isStripStep hL
  exact hstep hD hDin hDin'

/-- The strips between two levels. -/
private theorem IsSimple.exists_chain_between (h : T.IsSimple) (N : ℕ) :
    ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u < v → ¬T.IsMeetingLevel u →
      ¬T.IsMeetingLevel v → {x ∈ Icc u v | T.IsMeetingLevel x}.ncard ≤ N →
      ∃ Bs : List (VirtualTangleDiagram (n + n)), (∀ B ∈ Bs, B.IsBlockStrip) ∧
        ∀ {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {comp : Fin n → Fin L.numComponents}
          {τ : Fin n → ℝ → ℝ} (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ), L.IsGeneric →
        ∀ {D D' : VirtualTangleDiagram n} {point : Fin D.numCrossings → ℝ × ℝ}
          {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
          {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
          {point' : Fin D'.numCrossings → ℝ × ℝ}
          {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
          {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))},
          D.IsPlanar → L.IsTangleIn c (radiusAt ρ₀ ρ₁ u) D point ends (H.ends u) circle →
          L.IsTangleIn c (radiusAt ρ₀ ρ₁ v) D' point' ends' (H.ends v) circle' →
            VirtualTangleDiagram.IsStripChain D Bs D' := by
  induction N with
  | zero =>
    intro u v hu hv huv _ _ hN
    refine ⟨[], by simp, ?_⟩
    intro L c α ρ₀ ρ₁ comp τ H hL D D' point ends circle point' ends' circle' hD hin hin'
    refine .nil (H.isIso_of_no_meeting hL hu hv huv (fun x hx hm => ?_) hD hin hin')
    have hfin : {x ∈ Icc u v | T.IsMeetingLevel x}.Finite := h.finite_meetingLevels.subset
      fun x hx => ⟨⟨hu.1.trans hx.1.1, hx.1.2.trans hv.2⟩, hx.2⟩
    have hpos := (ncard_pos hfin).2 ⟨x, hx, hm⟩
    omega
  | succ N ih =>
    intro u v hu hv huv hmu hmv hN
    have hfin : {x ∈ Icc u v | T.IsMeetingLevel x}.Finite := h.finite_meetingLevels.subset
      fun x hx => ⟨⟨hu.1.trans hx.1.1, hx.1.2.trans hv.2⟩, hx.2⟩
    rcases Set.eq_empty_or_nonempty {x ∈ Icc u v | T.IsMeetingLevel x} with hnone | hsome
    · exact ih u v hu hv huv hmu hmv (by rw [hnone, ncard_empty]; exact Nat.zero_le _)
    obtain ⟨w, ⟨hwI, hmw⟩, hmin⟩ := exists_min_image _ id hfin hsome
    have hwv : w < v := lt_of_le_of_ne hwI.2 fun e => hmv (e ▸ hmw)
    have huw : u < w := lt_of_le_of_ne hwI.1 fun e => hmu (e ▸ hmw)
    obtain ⟨b, hb, hbmin⟩ := exists_min_image ({x ∈ Icc u v | T.IsMeetingLevel x ∧ w < x} ∪ {v}) id
      ((hfin.subset fun x hx => ⟨hx.1, hx.2.1⟩).union (finite_singleton v)) ⟨v, .inr rfl⟩
    have hwb : w < b := by
      rcases hb with hb | rfl
      exacts [hb.2.2, hwv]
    have hbv : b ≤ v := hbmin v (.inr rfl)
    set z := (w + b) / 2 with hz
    have hwz : w < z := by rw [hz]; linarith
    have hzb : z < b := by rw [hz]; linarith
    have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hv.2]⟩
    have hone : ∀ x ∈ Icc u z, T.IsMeetingLevel x ↔ x = w := fun x hx =>
      ⟨fun hm => le_antisymm (le_of_not_gt fun hlt => by
        have : b ≤ x := hbmin x (.inl ⟨⟨hx.1, by linarith [hx.2]⟩, hm, hlt⟩)
        linarith [hx.2]) (hmin x ⟨⟨hx.1, by linarith [hx.2]⟩, hm⟩), fun e => e ▸ hmw⟩
    have hmz : ¬T.IsMeetingLevel z := fun hm =>
      hwz.ne' ((hone z ⟨by linarith, le_rfl⟩).1 hm)
    obtain ⟨B, hB, hstep⟩ := h.exists_isStripStep hu hzI ⟨huw, hwz⟩ hone
    have hsub : {x ∈ Icc z v | T.IsMeetingLevel x} ⊆ {x ∈ Icc u v | T.IsMeetingLevel x} :=
      fun x hx => ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
    obtain ⟨Bs, hBs, hchain⟩ := ih z v hzI hv (by linarith) hmz hmv (by
      have hlt : {x ∈ Icc z v | T.IsMeetingLevel x}.ncard <
          {x ∈ Icc u v | T.IsMeetingLevel x}.ncard :=
        ncard_lt_ncard ((ssubset_iff_of_subset hsub).2
          ⟨w, ⟨hwI, hmw⟩, fun hw' => hwz.not_ge hw'.1.1⟩) hfin
      omega)
    refine ⟨B :: Bs, List.forall_mem_cons.2 ⟨hB, hBs⟩, ?_⟩
    intro L c α ρ₀ ρ₁ comp τ H hL D D' point ends circle point' ends' circle' hD hin hin'
    obtain ⟨D₁, point₁, ends₁, circle₁, hD₁, hin₁⟩ :=
      Link.exists_isTangleIn hL (H.radiusAt_pos hzI) (H.isRimList hzI hmz)
    exact .cons (hstep H hL hD hin hin₁) hD₁ (hchain H hL hD₁ hin₁ hin')

/-- **A picture of legs as iterated strips.** A simple table gives a list of block strips, the
same for all its pictures, which attached to the code over the inner disc give that over the
outer. -/
theorem IsSimple.exists_isStripChain (h : T.IsSimple) :
    ∃ Bs : List (VirtualTangleDiagram (n + n)), (∀ B ∈ Bs, B.IsBlockStrip) ∧
      ∀ {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {comp : Fin n → Fin L.numComponents}
        {τ : Fin n → ℝ → ℝ} (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ), L.IsGeneric →
      ∀ {D D' : VirtualTangleDiagram n} {point : Fin D.numCrossings → ℝ × ℝ}
        {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
        {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
        {point' : Fin D'.numCrossings → ℝ × ℝ}
        {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
        {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))},
        D.IsPlanar → L.IsTangleIn c ρ₀ D point ends (H.ends 0) circle →
        L.IsTangleIn c ρ₁ D' point' ends' (H.ends 1) circle' →
          VirtualTangleDiagram.IsStripChain D Bs D' := by
  obtain ⟨Bs, hBs, hchain⟩ := h.exists_chain_between _ 0 1 ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ zero_lt_one h.not_isMeetingLevel_zero h.not_isMeetingLevel_one le_rfl
  refine ⟨Bs, hBs, ?_⟩
  intro L c α ρ₀ ρ₁ comp τ H hL D D' point ends circle point' ends' circle' hD hin hin'
  have h₀ : radiusAt ρ₀ ρ₁ 0 = ρ₀ := by simp [radiusAt]
  have h₁ : radiusAt ρ₀ ρ₁ 1 = ρ₁ := by simp [radiusAt]
  exact hchain H hL hD (by rwa [h₀]) (by rwa [h₁])

end LegTable

end Canon

end
