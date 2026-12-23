import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.ArcModel
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegsTraced
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureCover
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PlacedArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Shadows

/-!
# The row of blocks traced

Below the first line a link whose points are those of the placed arcs and of the legs traces the
word of a row of blocks: in each block the arc on top passes over three others and nothing else
crosses.

## Main definitions

* `Canon.ChainMail.blockCrossings`: the three crossings of a block.

## Main results

* `Canon.ChainMail.traced_blocks`;
* `Canon.ChainMail.exists_mem_blockCrossings`, `Canon.ChainMail.blockCrossings_nodup`.
-/

noncomputable section

namespace Canon.ChainMail

open Set Real SlicedTangle

universe v

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The middle of an arc keeps near the centre of its block. -/
theorem abs_coreArc_add_le (b : Bool) (n : Fin 6) {τ : ℝ} (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16)) :
    |coreArc b n τ 0| + |coreArc b n τ 1| ≤ 3 :=
  (eventually_isModelPoint_coreArc b n hτ).self_of_nhds.1

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

variable (T) in
/-- The three crossings of a block, the arc on top first. -/
def blockCrossings (t : T.Simplex 3) : List (E × E) :=
  ([0, 1, 2] : List (Fin 3)).map fun i =>
    (placedArc T t 5 (meetingTime i), placedArc T t (crossedArc i) (meetingTime i))

/-- Arcs with one shadow are arcs of one block with one shadow there. -/
theorem eq_of_groundPoint_placedArc {t t' : T.Simplex 3} {n n' : Fin 6} {τ τ' : ℝ}
    (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16)) (hτ' : τ' ∈ Ioo (3 / 16 : ℝ) (13 / 16))
    (e : groundPoint (placedArc T t n τ) = groundPoint (placedArc T t' n' τ')) :
    t = t' ∧ groundPoint (coreArc (isPositive T t) n τ) =
      groundPoint (coreArc (isPositive T t') n' τ') := by
  obtain ⟨e₀, e₁⟩ := Prod.mk.inj e
  simp [placedArc] at e₀ e₁
  obtain rfl : t = t' := by
    refine tetPlace_injective (not_not.1 fun h => ?_)
    exact coreShadow_fst_ne h (abs_coreArc_add_le _ n hτ) (abs_coreArc_add_le _ n' hτ') (by
      simpa using e₀)
  set q := coreArc (isPositive T t) n τ
  set q' := coreArc (isPositive T t) n' τ'
  have : upturn !₂[q 0, q 1, 0] = upturn !₂[q' 0, q' 1, 0] := by
    ext i
    fin_cases i <;> simp [upturn] at e₀ e₁ ⊢ <;> linarith
  have h := upturn_injective this
  exact ⟨rfl, Prod.ext (by simpa [groundPoint] using congrArg (fun p : E => p 0) h)
    (by simpa [groundPoint] using congrArg (fun p : E => p 1) h)⟩

/-- The plane velocities of two placed arcs turn as those of the arcs do. -/
theorem exists_deriv_placedArc (t : T.Simplex 3) {n n' : Fin 6} {τ : ℝ}
    (e : groundPoint (coreArc (isPositive T t) n τ) = groundPoint (coreArc (isPositive T t) n' τ))
    {v v' : ℝ × ℝ}
    (hv : HasDerivAt (fun s => groundPoint (coreArc (isPositive T t) n s)) v τ)
    (hv' : HasDerivAt (fun s => groundPoint (coreArc (isPositive T t) n' s)) v' τ) :
    ∃ w w', HasDerivAt (fun s => groundPoint (placedArc T t n s)) w τ ∧
      HasDerivAt (fun s => groundPoint (placedArc T t n' s)) w' τ ∧
      Link.planeCross w w' = 2 * Link.planeCross v v' := by
  set p := groundPoint (coreArc (isPositive T t) n τ) with hp
  set k := 3 * deriv smoothAbs (p.1 + p.2) with hk
  have key : ∀ (m : Fin 6) (u : ℝ × ℝ),
      HasDerivAt (fun s => groundPoint (coreArc (isPositive T t) m s)) u τ →
      groundPoint (coreArc (isPositive T t) m τ) = p →
      HasDerivAt (fun s => groundPoint (placedArc T t m s))
        (u.1 + u.2, u.2 - u.1 + k * (u.1 + u.2)) τ := fun m u hu he => by
    have hx : HasDerivAt (fun s => coreArc (isPositive T t) m s 0) u.1 τ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hu
    have hy : HasDerivAt (fun s => coreArc (isPositive T t) m s 1) u.2 τ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hu
    have hs := (contDiff_smoothAbs.differentiable (by simp) (p.1 + p.2)).hasDerivAt.comp_of_eq τ
      (hx.fun_add hy) (by simp [← he, groundPoint])
    refine ((((hx.fun_add hy).const_add (16 * (4 * (tetPlace T t : ℝ) + 3 / 2))).prodMk
      ((hy.fun_sub hx).fun_add (hs.const_mul 3))).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    · simp [hk]
      ring
    · simp [groundPoint, placedArc, upturn]
  refine ⟨_, _, key n v hv rfl, key n' v' hv' e.symm, ?_⟩
  simp [Link.planeCross]
  ring

/-- A point of a leg over an arc is the point of that arc. -/
theorem legStrand_eq_placedArc {t : T.Simplex 3} {n : Fin 6} {τ : ℝ}
    (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16))
    {z : T.Simplex 2 × Bool} (hz : z ∈ blockRow T) {m : Fin 3} {h : ℝ}
    (hh : h ∈ legInterval (blockRow T) (capRow T) z m)
    (e : groundPoint (legStrand strandDisc (blockRow T) (capRow T) z m h) =
      groundPoint (placedArc T t n τ)) :
    legStrand strandDisc (blockRow T) (capRow T) z m h = placedArc T t n τ := by
  have hq := abs_coreArc_add_le (isPositive T t) n hτ
  obtain ⟨e₀, e₁⟩ := Prod.mk.inj e
  obtain ⟨hidx, s, hs, hs₀, hs₁⟩ := coreShadow_eq_legShadow (L := blockRow T) (L' := capRow T)
    (x := z) (n := tetPlace T t) hq (abs_strandDisc_fst_le m) hh.1.le
    (by simpa [legStrand, legPoint_apply_zero, placedArc] using e₀.symm)
    (by simpa [legStrand, legPoint, placedArc] using e₁.symm)
  obtain ⟨k, hk⟩ : ∃ k, holeOf (blockRow T) z = k := ⟨_, rfl⟩
  rw [hk] at hs₀ hs₁
  obtain rfl : z = holeSide T t k := by
    refine (List.idxOf_inj hz).1 ?_
    rw [idxOf_holeSide, ← hk, holeOf]
    simp only
    omega
  set b := isPositive T t with hb
  set v := coreArc b n τ 2
  have hs3 : s ≤ 3 := by
    have := abs_le.1 (abs_strandDisc_le m).1
    have h₀ := abs_le.1 ((le_add_of_nonneg_right (abs_nonneg (coreArc b n τ 1))).trans hq)
    have h₁ := abs_le.1 ((le_add_of_nonneg_left (abs_nonneg (coreArc b n τ 0))).trans hq)
    generalize k = k' at hs₀ hs₁
    fin_cases k' <;> simp [axisPoint, axisDirection] at hs₀ hs₁ <;> linarith
  obtain ⟨n', hn', -⟩ := existsUnique_blockArcEnds k m
  obtain ⟨τ', hτ', e'⟩ : ∃ τ', (τ' ≤ 1 / 4 ∨ 3 / 4 ≤ τ') ∧
      coreArc b n' τ' = axisPoint k s (strandDisc m).1 (strandDisc m).2 := by
    rcases hn' with hn' | hn'
    · refine ⟨(2 - s) / 4, .inl (by linarith), ?_⟩
      rw [coreArc_start b n' (by linarith), hn']
      congr 1
      ring
    · refine ⟨(2 + s) / 4, .inr (by linarith), ?_⟩
      rw [coreArc_finish b n' (by linarith), hn']
      congr 1
      ring
  have eg : groundPoint (coreArc b n τ) = groundPoint (coreArc b n' τ') := by
    rw [e', groundPoint, groundPoint, hs₀, hs₁]
    simp [axisPoint]
  obtain rfl : n = n' := by
    by_contra hne
    obtain ⟨i, -, hi, -⟩ := groundPoint_coreArc_eq b hne eg
    have := meetingTime_mem i
    rcases hτ' with h' | h' <;> linarith [this.1, this.2]
  obtain rfl : τ = τ' := coreArc_shadow_injective b n (Prod.ext (congrArg Prod.fst eg)
    (congrArg Prod.snd eg))
  have hp : placedArc T t n τ = legStrand strandDisc (blockRow T) (capRow T) (holeSide T t k) m
      (legHeight k s (strandDisc m).1) := by
    rw [placedArc, ← hb, e']
    exact translate_upturn_leg t k m hs hs3
  rw [hp] at e ⊢
  simp only [groundPoint_legStrand, Prod.mk.injEq] at e
  rw [e.2]

/-- The first line is in the range of a strand. -/
theorem linePoint_zero_mem (z : T.Simplex 2 × Bool) (m : Fin 3) :
    (25 : ℝ) ∈ legInterval (blockRow T) (capRow T) z m := by
  refine ⟨by linarith [(legHeight_one_mem (holeOf (blockRow T) z) (abs_strandDisc_fst_le m)).2],
    ?_⟩
  have := (archRadius_mem ((capRow T).idxOf z) (abs_strandDisc_fst_le m)).2
  have := twentyFive_le_stepStart (capRow T).length
  simp only [archHeight]
  linarith

variable {K : Link}
  (hlegs : ∀ x m, K.Follows (strandForward x.2 m) (legStrand strandDisc (blockRow T) (capRow T) x m)
    (legInterval (blockRow T) (capRow T) x m))
  (harcs : ∀ t n, K.Follows (arcForward (isPositive T t) n) (placedArc T t n)
    (Ioo (3 / 16) (13 / 16)))
  (hlow : ∀ q ∈ K.image, (groundPoint q).2 ≤ 25 →
    (∃ t n, ∃ τ ∈ Ioo (3 / 16 : ℝ) (13 / 16), q = placedArc T t n τ) ∨
      ∃ z ∈ blockRow T, ∃ m, ∃ h ∈ legInterval (blockRow T) (capRow T) z m,
        q = legStrand strandDisc (blockRow T) (capRow T) z m h)
include hlow

/-- What lies over an arc is the arc itself or the other arc of a crossing. -/
theorem exists_crossing_of_shadow {t : T.Simplex 3} {n : Fin 6} {τ : ℝ}
    (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16))
    {q : E} (hq : q ∈ K.image) (e : groundPoint q = groundPoint (placedArc T t n τ)) :
    q = placedArc T t n τ ∨ ∃ i, τ = meetingTime i ∧
      (n = crossedArc i ∧ q = placedArc T t 5 τ ∨ n = 5 ∧ q = placedArc T t (crossedArc i) τ) := by
  have h25 : (groundPoint q).2 ≤ 25 := e ▸ (groundPoint_placedArc_snd_le t n hτ).trans (by norm_num)
  rcases hlow q hq h25 with ⟨t', n', τ', hτ', rfl⟩ | ⟨z, hz, m, h, hh, rfl⟩
  · obtain ⟨rfl, eg⟩ := eq_of_groundPoint_placedArc hτ' hτ e
    rcases eq_or_ne n' n with rfl | hne
    · left
      rw [coreArc_shadow_injective _ _
        (Prod.ext (congrArg Prod.fst eg) (congrArg Prod.snd eg))]
    · right
      obtain ⟨i, rfl, rfl, ⟨a, b⟩ | ⟨a, b⟩⟩ := groundPoint_coreArc_eq _ hne eg
      · exact ⟨i, rfl, .inr ⟨b, by rw [a]⟩⟩
      · exact ⟨i, rfl, .inl ⟨b, by rw [a]⟩⟩
  · exact .inl (legStrand_eq_placedArc hτ hz hh e)

/-- An arc is simple but at the crossings on it. -/
theorem isSimplePoint_placedArc {t : T.Simplex 3} {n : Fin 6} {τ : ℝ}
    (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16))
    (hne : ∀ i, n = crossedArc i ∨ n = 5 → τ ≠ meetingTime i) :
    K.IsSimplePoint (placedArc T t n τ) := by
  refine Link.isSimplePoint_of_forall fun q hq e => ?_
  rcases exists_crossing_of_shadow hlow hτ hq e with h | ⟨i, hi, ⟨a, -⟩ | ⟨a, -⟩⟩
  exacts [h, absurd hi (hne i (.inl a)), absurd hi (hne i (.inr a))]

/-- Up to the first line a leg is simple. -/
theorem isSimplePoint_leg_low {z : T.Simplex 2 × Bool} (hz : z ∈ blockRow T) {m : Fin 3} {h : ℝ}
    (hh : h ∈ legInterval (blockRow T) (capRow T) z m) (h25 : h ≤ 25) :
    K.IsSimplePoint (legStrand strandDisc (blockRow T) (capRow T) z m h) := by
  refine Link.isSimplePoint_of_forall fun q hq e => ?_
  have hg : (groundPoint (legStrand strandDisc (blockRow T) (capRow T) z m h)).2 = h := by
    rw [groundPoint_legStrand]
  rcases hlow q hq (by rw [e, hg]; exact h25) with ⟨t, n, τ, hτ, rfl⟩ | ⟨z', hz', m', h', -, rfl⟩
  · exact (legStrand_eq_placedArc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hz hh e.symm).symm
  · simp only [groundPoint_legStrand, Prod.mk.injEq] at e
    obtain ⟨e₀, rfl⟩ := e
    by_contra hne
    obtain ⟨j, -, hwin, -⟩ := exists_step isStrandPlacement_strandDisc (blockRow_perm_capRow T)
        capRow_nodup
      (a := (z', m')) (b := (z, m)) hz' hz (fun e => hne (by simp [← (Prod.mk.inj e).1,
        ← (Prod.mk.inj e).2]))
      (by linarith [hh.1, (legHeight_one_mem (holeOf (blockRow T) z) (abs_strandDisc_fst_le m)).1])
      e₀
    have := hwin.1
    simp only [stepStart] at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

include hlegs

/-- An arc from the first line of its left end into the block, and out to that of its right
end. -/
theorem dirLeads_ends (t : T.Simplex 3) (n : Fin 6) :
    K.DirLeads (arcForward (isPositive T t) n)
        (linePoint strandDisc (blockRow T) (capRow T) 0
          (holeSide T t (blockArcEnds n).1.1, (blockArcEnds n).1.2))
        (placedArc T t n (1 / 5)) ∧
      K.DirLeads (arcForward (isPositive T t) n) (placedArc T t n (4 / 5))
        (linePoint strandDisc (blockRow T) (capRow T) 0
          (holeSide T t (blockArcEnds n).2.1, (blockArcEnds n).2.2)) := by
  have key : ∀ (k : Fin 4) (m : Fin 3),
      K.DirLeads (strandForward (holeSide T t k).2 m)
        (legStrand strandDisc (blockRow T) (capRow T) (holeSide T t k) m
          (legHeight k (6 / 5) (strandDisc m).1))
        (linePoint strandDisc (blockRow T) (capRow T) 0 (holeSide T t k, m)) := by
    intro k m
    set z := holeSide T t k
    have hz : z ∈ blockRow T := holeSide_mem t k
    have ek : holeOf (blockRow T) z = k := (blockMiddle_leg (idxOf_holeSide (T := T)) t k).2
    have hu := abs_le.1 (abs_strandDisc_le m).1
    have hlo : legHeight k 1 (strandDisc m).1 < legHeight k (6 / 5) (strandDisc m).1 ∧
        legHeight k (6 / 5) (strandDisc m).1 < 25 := by
      fin_cases k <;> simp [legHeight] <;> constructor <;> linarith
    obtain ⟨hA, hB⟩ := linePoint_zero_mem z m
    have hI : ∀ s ∈ Icc (legHeight k (6 / 5) (strandDisc m).1) 25,
        s ∈ legInterval (blockRow T) (capRow T) z m := fun s hs =>
      ⟨by rw [ek]; linarith [hs.1, hlo.1], lt_of_le_of_lt hs.2 hB⟩
    rw [linePoint, lineHeight, show stepStart 0 = 25 by simp [stepStart]]
    exact (hlegs z m).dirLeads hlo.2 hI fun s hs =>
      isSimplePoint_leg_low hlow hz (hI s ⟨hs.1.le, hs.2.le⟩) hs.2.le
  obtain ⟨d₁, d₂⟩ := arcForward_ends (isPositive T t) n
  constructor
  · have := key (blockArcEnds n).1.1 (blockArcEnds n).1.2
    rw [holeSide_eq, d₁, ← holeSide_eq] at this
    have := this.symm
    rw [Bool.not_not] at this
    rwa [placedArc_left t n (by norm_num) (by norm_num),
      show (2 : ℝ) - 4 * (1 / 5) = 6 / 5 by norm_num]
  · have := key (blockArcEnds n).2.1 (blockArcEnds n).2.2
    rw [holeSide_eq, d₂, ← holeSide_eq] at this
    rwa [placedArc_right t n (by norm_num) (by norm_num),
      show (4 : ℝ) * (4 / 5) - 2 = 6 / 5 by norm_num]

omit hlegs
include harcs

/-- An arc between two of its simple points without crossing between. -/
theorem dirLeads_placedArc {t : T.Simplex 3} {n : Fin 6} {a b : ℝ} (ha : 1 / 5 ≤ a) (hab : a < b)
    (hb : b ≤ 4 / 5) (hne : ∀ i, n = crossedArc i ∨ n = 5 → meetingTime i ∉ Ioo a b) :
    K.DirLeads (arcForward (isPositive T t) n) (placedArc T t n a) (placedArc T t n b) :=
  (harcs t n).dirLeads hab (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs =>
    isSimplePoint_placedArc hlow ⟨by linarith [hs.1], by linarith [hs.2]⟩
      fun i hi e => hne i hi (e ▸ hs)

include hlegs

variable {κ : Type v}

/-- **A block is traced.** -/
theorem traced_tetrahedronBlock (τ : T.Simplex 3) {b : Bool} (hb : isPositive T τ = b)
    (p q r s t u : κ) :
    Traced K (tetrahedronBlock (Coupon := NoCoupon κ) b p q r s t u).slices []
      ((rowStrands (blockSides T τ)).map (linePoint strandDisc (blockRow T) (capRow T) 0))
      (blockCrossings T τ) := by
  subst hb
  set b := isPositive T τ with hb
  set F := fun k m => linePoint strandDisc (blockRow T) (capRow T) 0 (holeSide T τ k, m) with hF
  set A := placedArc T τ with hA
  obtain ⟨hm₀, hm₁, hm₂⟩ : meetingTime 0 ∈ Ioo (1 / 4 : ℝ) (17 / 50) ∧ meetingTime 1 = 1 / 2 ∧
      meetingTime 2 = 1 - meetingTime 0 :=
    ⟨sideMeeting_spec.1, rfl, rfl⟩
  obtain ⟨m0, m0'⟩ := hm₀
  have hsF : ∀ k m, K.IsSimplePoint (F k m) := fun k m => by
    simp only [F, linePoint, lineHeight, show stepStart 0 = 25 by simp [stepStart]]
    exact isSimplePoint_leg_low hlow (holeSide_mem τ k)
      (linePoint_zero_mem _ m) le_rfl
  have hsA : ∀ n s, s ∈ Icc (1 / 5 : ℝ) (4 / 5) →
      (s ≠ meetingTime 0 ∧ s ≠ meetingTime 1 ∧ s ≠ meetingTime 2) → K.IsSimplePoint (A n s) :=
    fun n s hs hne => isSimplePoint_placedArc hlow ⟨by linarith [hs.1], by linarith [hs.2]⟩
      fun i _ => by fin_cases i <;> simp [hne]
  have s15 : ∀ n, K.IsSimplePoint (A n (1 / 5)) := fun n =>
    hsA n _ (by norm_num) ⟨by linarith, by linarith, by linarith⟩
  have s45 : ∀ n, K.IsSimplePoint (A n (4 / 5)) := fun n =>
    hsA n _ (by norm_num) ⟨by linarith, by linarith, by linarith⟩
  have piece := fun n a c ha hac hc hn =>
    dirLeads_placedArc harcs hlow (t := τ) (n := n) (a := a) (b := c) ha hac hc hn
  have ends := dirLeads_ends hlegs hlow τ
  have fwd : ∀ n, arcForward (isPositive T τ) n = ![false, !b, true, true, true, true] n :=
    fun _ => rfl
  have top : ∀ m m' k k', (k, m) ≠ (k', m') → F k m ≠ F k' m' := by
    intro m m' k k' hne e
    simp only [F, linePoint, lineHeight] at e
    have e₀ := congrArg (fun p : E => groundPoint p) e
    simp only [groundPoint_legStrand, Prod.mk.injEq, and_true] at e₀
    by_contra
    obtain ⟨j, -, hwin, -⟩ := exists_step isStrandPlacement_strandDisc (blockRow_perm_capRow T)
        capRow_nodup
      (a := (holeSide T τ k, m)) (b := (holeSide T τ k', m')) (holeSide_mem τ k)
      (holeSide_mem τ k') (fun h => hne (by
        have := congrArg (blockRow T).idxOf (Prod.mk.inj h).1
        rw [idxOf_holeSide, idxOf_holeSide] at this
        exact Prod.ext (Fin.ext (by simpa using this)) (Prod.mk.inj h).2))
      (by simp [stepStart]; norm_num) e₀
    have := hwin.1
    simp only [stepStart] at this
    push_cast at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have far : ∀ k m n s, s ∈ Ioo (3 / 16 : ℝ) (13 / 16) → F k m ≠ A n s := fun k m n s hs e => by
    have : (groundPoint (A n s)).2 ≤ 12 := groundPoint_placedArc_snd_le τ n hs
    rw [← e] at this
    simp only [F, linePoint, lineHeight, groundPoint_legStrand, stepStart] at this
    norm_num at this
  -- the arcs that cross nothing, and the others up to their crossings
  obtain ⟨p₁, p₂⟩ := ends 0
  obtain ⟨r₁, r₂⟩ := ends 2
  obtain ⟨q₁, q₂⟩ := ends 1
  obtain ⟨s₁, s₂⟩ := ends 3
  obtain ⟨t₁, t₂⟩ := ends 4
  obtain ⟨u₁, u₂⟩ := ends 5
  have free : ∀ n, n = 0 ∨ n = 2 → ∀ i, ¬(n = crossedArc i ∨ n = 5) := by decide
  have cupP : K.DirLeads false (F 0 0) (F 3 2) :=
    (p₁.trans (piece 0 _ (4 / 5) le_rfl (by norm_num) le_rfl
      fun i hi => absurd hi (free 0 (.inl rfl) i)) (s15 0)).trans p₂ (s45 0)
  have cupR : K.DirLeads true (F 0 2) (F 1 0) :=
    (r₁.trans (piece 2 _ (4 / 5) le_rfl (by norm_num) le_rfl
      fun i hi => absurd hi (free 2 (.inr rfl) i)) (s15 2)).trans r₂ (s45 2)
  have only : ∀ n i, n = crossedArc i → ∀ i', n = crossedArc i' ∨ n = 5 → i' = i := by decide
  set S := (blockRow T) with hSdef
  set y : Fin 3 → E := fun i => A (crossedArc i) (meetingTime i) with hy
  set x : Fin 3 → E := fun i => A 5 (meetingTime i) with hx
  have hmem : ∀ i, meetingTime i ∈ Ioo (1 / 5 : ℝ) (4 / 5) := fun i =>
    ⟨by linarith [(meetingTime_mem i).1], by linarith [(meetingTime_mem i).2]⟩
  have before : ∀ i, K.DirLeads (arcForward (isPositive T τ) (crossedArc i))
      (A (crossedArc i) (1 / 5)) (y i) := fun i =>
    piece _ _ _ le_rfl (hmem i).1 (hmem i).2.le fun i' hi' h =>
      absurd h.2 (by rw [only _ i rfl i' hi']; exact lt_irrefl _)
  have after : ∀ i, K.DirLeads (arcForward (isPositive T τ) (crossedArc i))
      (y i) (A (crossedArc i) (4 / 5)) := fun i =>
    piece _ _ _ (hmem i).1.le (hmem i).2 le_rfl fun i' hi' h =>
      absurd h.1 (by rw [only _ i rfl i' hi']; exact lt_irrefl _)
  -- the arc on top, by its three crossings
  have out : ∀ a c, (c ≤ meetingTime 0 ∨ meetingTime 0 ≤ a) →
      (c ≤ meetingTime 1 ∨ meetingTime 1 ≤ a) → (c ≤ meetingTime 2 ∨ meetingTime 2 ≤ a) →
      ∀ i, meetingTime i ∉ Ioo a c := fun a c h0 h1 h2 i h => by
    have := h.1
    have := h.2
    fin_cases i <;> [rcases h0 with h0 | h0; rcases h1 with h1 | h1; rcases h2 with h2 | h2] <;>
      simp at * <;> linarith
  have uRun : K.Visits true (A 5 (1 / 5)) [x 0, x 1, x 2] (F 3 0) := by
    refine .cons (m := A 5 (21 / 50)) ?_ ?_ (hsA _ _ (by norm_num) ⟨by linarith, by linarith,
      by linarith⟩) (.cons (m := A 5 (29 / 50)) ?_ ?_ (hsA _ _ (by norm_num) ⟨by linarith,
        by linarith, by linarith⟩) (.cons (m := F 3 0) ?_ ?_ (hsF 3 0) (.nil _)))
    · exact piece 5 _ _ le_rfl (hmem 0).1 (hmem 0).2.le fun i _ =>
        out _ _ (.inl le_rfl) (.inl (by linarith)) (.inl (by linarith)) i
    · exact piece 5 _ _ (hmem 0).1.le (by linarith) (by norm_num) fun i _ =>
        out _ _ (.inr le_rfl) (.inl (by linarith)) (.inl (by linarith)) i
    · exact piece 5 _ _ (by norm_num) (by linarith) (hmem 1).2.le fun i _ =>
        out _ _ (.inr (by linarith)) (.inl le_rfl) (.inl (by linarith)) i
    · exact piece 5 _ _ (hmem 1).1.le (by linarith) (by norm_num) fun i _ =>
        out _ _ (.inr (by linarith)) (.inr le_rfl) (.inl (by linarith)) i
    · exact piece 5 _ _ (by norm_num) (by linarith) (hmem 2).2.le fun i _ =>
        out _ _ (.inr (by linarith)) (.inr (by linarith)) (.inl le_rfl) i
    · exact (piece 5 _ (4 / 5) (hmem 2).1.le (hmem 2).2 le_rfl fun i _ =>
        out _ _ (.inr (by linarith)) (.inr (by linarith)) (.inr le_rfl) i).trans u₂ (s45 5)
  -- the three crossings
  set f : Fin 3 → TangleEnd κ := ![(s, true), (q, !b), (t, false)] with hf
  set pt : Fin 3 → E := ![A 3 (1 / 5), A 1 (1 / 5), A 4 (4 / 5)] with hpt
  have hyu : ∀ i : Fin 3, K.Visits (f i).2 (pt i) [y i] (F 2 i) := fun i => by
    refine .cons ?_ ?_ (hsF _ _) (.nil _) <;> fin_cases i
    · exact before 0
    · exact before 1
    · exact (after 2).symm
    · exact (after 0).trans s₂ (s45 3)
    · exact (after 1).trans q₂ (s45 1)
    · exact (t₁.trans (before 2) (s15 4)).symm
  have hcross : ∀ i : Fin 3, K.Crosses true true (f i).2 (x i) (y i) := fun i => by
    obtain ⟨e, hz⟩ := coreArc_meets b i
    obtain ⟨v, w, hv, hw, hpos⟩ := coreArc_planeCross b i
    obtain ⟨v', w', hv', hw', hcr⟩ := exists_deriv_placedArc τ e hv hw
    have hI : meetingTime i ∈ Ioo (3 / 16 : ℝ) (13 / 16) :=
      ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩
    refine ⟨?_, ?_, ?_⟩
    · have e₀ := congrArg Prod.fst e
      have e₁ := congrArg Prod.snd e
      simp [x, y, A, groundPoint, placedArc, upturn] at e₀ e₁ ⊢
      constructor <;> rw [e₀, e₁]
    · simpa [x, y, A, placedArc, upturn] using hz
    · fin_cases i
      · refine Link.Follows.turnsLeft (harcs τ 5) (harcs τ 3) hI hI hw' hv' ?_
        simp [Link.planeCross] at hcr hpos ⊢
        nlinarith
      · refine Link.Follows.turnsLeft (harcs τ 5) (harcs τ 1) hI hI hw' hv' ?_
        simp [Link.planeCross] at hcr hpos ⊢
        nlinarith
      · have hneg : HasDerivAt (fun σ => groundPoint (placedArc T τ 4 (-σ))) (-v')
            (-meetingTime 2) := by
          have := hv'.scomp_of_eq (-meetingTime 2) (hasDerivAt_neg _) (neg_neg _).symm
          simpa [crossedArc, Function.comp_def] using this
        have := Link.Follows.turnsLeft (harcs τ 5) (harcs τ 4).comp_neg hI
          (t' := -meetingTime 2) (by rw [mem_preimage, neg_neg]; exact hI) hw' hneg (by
            simp [Link.planeCross] at hcr hpos ⊢
            nlinarith)
        simpa [x, y, A, crossedArc, f, arcForward] using this
  have hpass := Traced.passRight (L := K) (u, true) true f (x := x) (y := y) (pt := pt)
    (qt := F 2) [0, 1, 2] (s15 5) (fun i _ => by fin_cases i <;> simp [pt, s15, s45, -one_div]) uRun
    (fun i _ => hyu i) fun i _ => hcross i
  have hrow : (rowStrands (blockSides T τ)).map (linePoint strandDisc (blockRow T) (capRow T) 0) =
      [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, F 1 2, F 2 0, F 2 1, F 2 2, F 3 0, F 3 1, F 3 2] := by
    simp [blockSides_eq, rowStrands, List.ofFn_succ, F]
  rw [hrow]
  have cups : Traced K (blockCups (Coupon := NoCoupon κ) b p q r s t u).slices []
      [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, F 1 2, A 5 (1 / 5), A 3 (1 / 5), A 1 (1 / 5),
        A 4 (4 / 5), F 3 1, F 3 2] [] := by
    have hs := hsF
    have cq : K.DirLeads b (A 1 (1 / 5)) (F 0 1) := by
      simpa [fwd, F, A, blockArcEnds, hSdef, -one_div] using q₁.symm
    have cs : K.DirLeads false (A 3 (1 / 5)) (F 1 1) := s₁.symm
    have ct : K.DirLeads false (F 3 1) (A 4 (4 / 5)) := t₂.symm
    have cu : K.DirLeads false (A 5 (1 / 5)) (F 1 2) := u₁.symm
    refine Traced.cons (X := []) (Q := [F 0 0, F 3 2]) ?_ (Traced.cons (X := [])
      (Q := [F 0 0, F 0 1, A 1 (1 / 5), F 3 2]) ?_ (Traced.cons (X := [])
      (Q := [F 0 0, F 0 1, F 0 2, F 1 0, A 1 (1 / 5), F 3 2]) ?_ (Traced.cons (X := [])
      (Q := [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, A 3 (1 / 5), A 1 (1 / 5), F 3 2]) ?_
      (Traced.cons (X := [])
      (Q := [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, A 3 (1 / 5), A 1 (1 / 5), A 4 (4 / 5), F 3 1,
        F 3 2]) ?_ (Traced.cons (X := []) ?_ (.nil _))))))
    · exact ⟨by simp [hs], [], [], [], [], [_, _], [], rfl, rfl, .nil, .nil, _, _, rfl, rfl, rfl,
        top _ _ _ _ (by decide), cupP.symm⟩
    · exact ⟨by simp [hs, s15, -one_div], [F 0 0], [], [F 3 2], [F 0 0], [_, _], [F 3 2], rfl, rfl,
        TracedStrands.refl rfl, TracedStrands.refl rfl, _, _, rfl, rfl, rfl,
        far _ _ _ _ (by norm_num), cq⟩
    · exact ⟨by simp [hs, s15, -one_div], [F 0 0, F 0 1], [], [A 1 (1 / 5), F 3 2],
        [F 0 0, F 0 1], [_, _],
        [A 1 (1 / 5), F 3 2], rfl, rfl, TracedStrands.refl rfl, TracedStrands.refl rfl, _, _, rfl,
        rfl, rfl, top _ _ _ _ (by decide), cupR.symm⟩
    · exact ⟨by simp [hs, s15, -one_div], [F 0 0, F 0 1, F 0 2, F 1 0], [], [A 1 (1 / 5), F 3 2],
        [F 0 0, F 0 1, F 0 2, F 1 0], [_, _], [A 1 (1 / 5), F 3 2], rfl, rfl,
        TracedStrands.refl rfl, TracedStrands.refl rfl, _, _, rfl, rfl, rfl,
        far _ _ _ _ (by norm_num), cs⟩
    · exact ⟨by simp [hs, s15, s45, -one_div],
        [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, A 3 (1 / 5), A 1 (1 / 5)], [], [F 3 2],
        [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, A 3 (1 / 5), A 1 (1 / 5)], [_, _], [F 3 2], rfl, rfl,
        TracedStrands.refl rfl, TracedStrands.refl rfl, _, _, rfl, rfl, rfl,
        (far _ _ _ _ (by norm_num)).symm, ct⟩
    · exact ⟨by simp [hs, s15, s45, -one_div], [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1], [],
        [A 3 (1 / 5), A 1 (1 / 5), A 4 (4 / 5), F 3 1, F 3 2],
        [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1], [_, _],
        [A 3 (1 / 5), A 1 (1 / 5), A 4 (4 / 5), F 3 1, F 3 2], rfl, rfl,
        TracedStrands.refl rfl, TracedStrands.refl rfl, _, _, rfl, rfl, rfl,
        far _ _ _ _ (by norm_num), cu⟩
  have hw := hpass.whisker (l := [(p, true), (q, b), (r, false)] ++ [(r, true), (s, false),
      (u, false)]) (r := [(t, true), (p, false)])
    (Pl := [F 0 0, F 0 1, F 0 2, F 1 0, F 1 1, F 1 2]) (Pr := [F 3 1, F 3 2]) rfl rfl
    (by simp [hsF]) (by simp [hsF])
  have := cups.append hw
  simpa [tetrahedronBlock, slices_comp, slices_whiskerLeft, slices_whiskerRight, passDiagram, f,
    pt, x, y, blockCrossings, Slice.whisker, List.map_map, Function.comp_def, crossedArc, A,
    List.append_assoc] using this

/-- The word of a row of blocks is traced. -/
theorem traced_blocks (ec : T.Simplex 1 → κ) : ∀ ts : List (T.Simplex 3),
    Traced K (blocks (Coupon := NoCoupon κ) T ec ts).slices []
      ((rowStrands (ts.flatMap (blockSides T))).map
          (linePoint strandDisc (blockRow T) (capRow T) 0))
      (ts.flatMap (blockCrossings T))
  | [] => .nil _
  | τ :: ts => by
    have hblock : Traced K (block (Coupon := NoCoupon κ) T ec τ).slices []
        ((rowStrands (blockSides T τ)).map (linePoint strandDisc (blockRow T) (capRow T) 0))
        (blockCrossings T τ) := by
      unfold block
      by_cases h : T.sign τ = 1
      · have hb : isPositive T τ = true := by simp [isPositive, h]
        rw [dif_pos h]
        simpa [positiveBlock] using traced_tetrahedronBlock hlegs harcs hlow τ hb _ _ _ _ _ _
      · have hb : isPositive T τ = false := by simp [isPositive, h]
        rw [dif_neg h]
        simpa [negativeBlock] using traced_tetrahedronBlock hlegs harcs hlow τ hb _ _ _ _ _ _
    have hs : ∀ p ∈ (rowStrands (blockSides T τ)).map
        (linePoint strandDisc (blockRow T) (capRow T) 0),
        K.IsSimplePoint p := fun p hp => by
      obtain ⟨⟨z, m⟩, hz, rfl⟩ := List.mem_map.1 hp
      simp only [linePoint, lineHeight, show stepStart 0 = 25 by simp [stepStart]]
      exact isSimplePoint_leg_low hlow
        (List.mem_flatMap.2 ⟨τ, by simp, mem_rowStrands.1 hz⟩)
        (linePoint_zero_mem z m) le_rfl
    have hlen : ((rowStrands (blockSides T τ)).map
        (linePoint strandDisc (blockRow T) (capRow T) 0)).length =
        ((blockSides T τ).flatMap (sideEnds T ec)).length := by
      simp [blockSides_eq, rowStrands, List.ofFn_succ, sideEnds]
      split_ifs <;> simp
    have h₁ := hblock.whisker (l := []) (r := []) (Pl := []) (Pr := []) rfl rfl (by simp) (by simp)
    have h₂ := (traced_blocks ec ts).whisker (l := (blockSides T τ).flatMap (sideEnds T ec))
      (r := []) (Pl := (rowStrands (blockSides T τ)).map
          (linePoint strandDisc (blockRow T) (capRow T) 0))
      (Pr := []) hlen rfl hs (by simp)
    simp only [List.nil_append, List.append_nil] at h₁ h₂
    simpa [blocks, tensor, slices_comp, slices_whiskerLeft, slices_whiskerRight,
      rowStrands_append] using h₁.append h₂

omit hlegs harcs

/-- Below the first line every double point is a crossing of a block. -/
theorem exists_mem_blockCrossings {q : E} (hq : q ∈ K.image) (h25 : (groundPoint q).2 ≤ 25)
    (hd : ¬K.IsSimplePoint q) : ∃ t, ∃ z ∈ blockCrossings T t, q = z.1 ∨ q = z.2 := by
  rcases hlow q hq h25 with ⟨t, n, τ, hτ, rfl⟩ | ⟨z, hz, m, h, hh, rfl⟩
  · obtain ⟨i, hn, rfl⟩ : ∃ i, (n = crossedArc i ∨ n = 5) ∧ τ = meetingTime i := by
      by_contra hno
      push Not at hno
      exact hd (isSimplePoint_placedArc hlow ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hno)
    refine ⟨t, _, List.mem_map.2 ⟨i, by fin_cases i <;> simp, rfl⟩, ?_⟩
    rcases hn with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  · rw [groundPoint_legStrand] at h25
    exact absurd (isSimplePoint_leg_low hlow hz hh h25) hd

omit hlow in
/-- The crossings of different blocks and of one block lie over different points. -/
theorem blockCrossings_nodup {ts : List (T.Simplex 3)} (hts : ts.Nodup) :
    ((ts.flatMap (blockCrossings T)).map fun z => groundPoint z.1).Nodup ∧
      ∀ z ∈ ts.flatMap (blockCrossings T), (groundPoint z.1).2 < 25 := by
  have hI : ∀ i, meetingTime i ∈ Ioo (3 / 16 : ℝ) (13 / 16) := fun i =>
    ⟨by linarith [(meetingTime_mem i).1], by linarith [(meetingTime_mem i).2]⟩
  refine ⟨?_, fun z hz => ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t _ => ?_, hts.imp fun {t t'} hne p hp hp' => ?_⟩
    · rw [blockCrossings, List.map_map]
      refine List.Nodup.map (fun i j e => strictMono_meetingTime.injective ?_) (by decide)
      exact coreArc_shadow_injective _ 5 (Prod.ext
        (congrArg Prod.fst (eq_of_groundPoint_placedArc (hI i) (hI j) e).2)
        (congrArg Prod.snd (eq_of_groundPoint_placedArc (hI i) (hI j) e).2))
    · simp only [blockCrossings, List.map_map, List.mem_map] at hp hp'
      obtain ⟨i, -, rfl⟩ := hp
      obtain ⟨j, -, e⟩ := hp'
      exact hne (eq_of_groundPoint_placedArc (hI i) (hI j) e.symm).1
  · obtain ⟨t, -, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    linarith [groundPoint_placedArc_snd_le t 5 (hI i)]

end Canon.ChainMail

end
