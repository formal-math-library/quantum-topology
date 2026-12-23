import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingAxes

/-!
# A site on a closed braid with a copy

A link drawn by a closed word, together with a near copy of one component in the blackboard
framing, is drawn by the block cable of the word, each component and the copy keeping its
blackboard framing number. At a crossing site the copy meets the upper
branch at a crossing in the grid of the crossing of the site.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.eventually_exists_cableCrossing`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

open BraidGroup BraidWord CableFormula LinkDiagram

/-- Parameters in different classes modulo one stay apart. -/
private lemma exists_gap {ι : Type*} [Finite ι] (t : ι → ℝ) (a : ℝ) :
    ∃ η > 0, ∀ x, (∀ m : ℤ, t x + m ≠ a) → ∀ m : ℤ, η ≤ |t x + m - a| := by
  have hpos : ∀ x, ∃ η : ℝ, 0 < η ∧ ((∀ m : ℤ, t x + m ≠ a) → ∀ m : ℤ, η ≤ |t x + m - a|) := by
    intro x
    rcases eq_or_ne (Int.fract (t x - a)) 0 with h | h
    · refine ⟨1, one_pos, fun hx => absurd ?_ (hx (-⌊t x - a⌋))⟩
      have := Int.fract_add_floor (t x - a)
      push_cast
      linarith
    · refine ⟨min (Int.fract (t x - a)) (1 - Int.fract (t x - a)),
        lt_min ((Int.fract_nonneg _).lt_of_ne h.symm) (sub_pos.2 (Int.fract_lt_one _)),
        fun _ m => ?_⟩
      have e : t x + m - a = Int.fract (t x - a) + ((⌊t x - a⌋ + m : ℤ) : ℝ) := by
        push_cast
        linarith [Int.fract_add_floor (t x - a)]
      rw [e]
      rcases le_or_gt 0 (⌊t x - a⌋ + m) with h0 | h0
      · have h0' : (0 : ℝ) ≤ ((⌊t x - a⌋ + m : ℤ) : ℝ) := by exact_mod_cast h0
        exact (min_le_left _ _).trans (le_abs.2 (.inl (by linarith)))
      · have h0' : ((⌊t x - a⌋ + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega :
          ⌊t x - a⌋ + m ≤ -1)
        exact (min_le_right _ _).trans (le_abs.2 (.inr (by linarith)))
  choose η hη hη' using hpos
  obtain ⟨η₀, hη₀, hmin⟩ : ∃ η₀ > 0, ∀ x, η₀ ≤ η x := by
    obtain ⟨η₀, h⟩ := (((eventually_all.2 fun x =>
      (eventually_le_nhds (hη x)).filter_mono nhdsWithin_le_nhds : ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∀ x, e ≤ η x)).and self_mem_nhdsWithin).exists
    exact ⟨η₀, h.2, h.1⟩
  exact ⟨η₀, hη₀, fun x hx m => (hmin x).trans (hη' x hx m)⟩

namespace SpatialFramedLink.CrossingSite

variable {F : SpatialFramedLink} {n : ℕ} {w : BraidWord n}
  {f : Fin n → Fin F.numComponents} {i j : Fin F.numComponents} {p : ℝ × ℝ} {r : ℝ}

/-- Inside the site the upper branch runs with velocity `(1, 1, 0)`. -/
lemma hasDerivAt_upper (hs : F.CrossingSite i j p r) {s : ℝ} (h : |s| < r) :
    HasDerivAt (F.curve i) !₂[1, 1, 0] (hs.upper + s) := by
  have hl : HasDerivAt (fun t : ℝ => (!₂[p.1, p.2, 1] : EuclideanSpace ℝ (Fin 3)) +
      (t - hs.upper) • !₂[1, 1, 0]) !₂[1, 1, 0] (hs.upper + s) := by
    simpa using (((hasDerivAt_id' (hs.upper + s)).sub_const hs.upper).smul_const
      (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3))).const_add !₂[p.1, p.2, 1]
  refine hl.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (hs.upper + s) (sub_pos.2 h)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |t - hs.upper| ≤ r := by
    have := abs_add_le (t - (hs.upper + s)) s
    rw [show t - (hs.upper + s) + s = t - hs.upper by ring] at this
    linarith
  have := (hs.upper_eq (t - hs.upper) hle).1
  rw [add_sub_cancel] at this
  rw [this]
  ext k
  fin_cases k <;> simp

/-- Inside the site the pushes of the lower branch run with velocity `(-1, 1, 0)`. -/
lemma hasDerivAt_pushOff_lower (hs : F.CrossingSite i j p r) (ε : ℝ) {s : ℝ} (h : |s| < r) :
    HasDerivAt (F.pushOff j ε) !₂[-1, 1, 0] (hs.lower + s) := by
  have hl : HasDerivAt (fun t : ℝ => (!₂[p.1 - ε, p.2 - ε, -1] : EuclideanSpace ℝ (Fin 3)) +
      (t - hs.lower) • !₂[-1, 1, 0]) !₂[-1, 1, 0] (hs.lower + s) := by
    simpa using (((hasDerivAt_id' (hs.lower + s)).sub_const hs.lower).smul_const
      (!₂[-1, 1, 0] : EuclideanSpace ℝ (Fin 3))).const_add !₂[p.1 - ε, p.2 - ε, -1]
  refine hl.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (hs.lower + s) (sub_pos.2 h)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |t - hs.lower| ≤ r := by
    have := abs_add_le (t - (hs.lower + s)) s
    rw [show t - (hs.lower + s) + s = t - hs.lower by ring] at this
    linarith
  obtain ⟨e1, e2⟩ := hs.lower_eq (t - hs.lower) hle
  rw [add_sub_cancel] at e1 e2
  rw [pushOff, e1, e2]
  ext k
  fin_cases k <;> simp <;> ring

/-- The crossing of a word that lies at a site is positive, its upper strand in the right of the
two positions, and the components there are those of the site. -/
theorem crossing_labels (hs : F.CrossingSite i j p r) (W : w.closureDiagram.Drawing F.toLink)
    (hf : w.LabelsPositions F.toLink W.strand f) {c₀ : Fin w.length}
    (hc : SameParam (W.strand (c₀, true)) (i, hs.upper)) :
    SameParam (W.strand (c₀, false)) (j, hs.lower) ∧ (w.get c₀).2 = true ∧
      f (topOf w c₀ (right (w.get c₀).1)) = i ∧ f (topOf w c₀ (left (w.get c₀).1)) = j := by
  obtain ⟨hu, -⟩ := hs.upper_eq 0 (by simpa using hs.pos.le)
  obtain ⟨hl, -⟩ := hs.lower_eq 0 (by simpa using hs.pos.le)
  rw [add_zero] at hu hl
  have hsh : F.toLink.shadow i hs.upper = F.toLink.shadow j hs.lower := by
    simp [Link.shadow, hu, hl]
  have hlow : SameParam (W.strand (c₀, false)) (j, hs.lower) := by
    rcases W.generic.sameParam_or (p := (j, hs.lower)) (q := W.strand (c₀, false))
      (r := (i, hs.upper)) (hsh.symm.trans
        ((F.toLink.shadow_eq_of_sameParam hc).trans (W.meets c₀)))
      hsh.symm with h | h | h
    · exact SameParam.symm h
    · exact absurd h.1 hs.ne.symm
    · have := W.higher c₀
      erw [F.toLink.curve_eq_of_sameParam (h.trans hc.symm)] at this
      exact absurd this (lt_irrefl _)
  have hpos : (w.get c₀).2 = true := by
    refine (W.positive c₀).2 ?_
    have d1 := hs.hasDerivAt_upper (s := 0) (by simpa using hs.pos)
    have d2 := hs.hasDerivAt_pushOff_lower 0 (s := 0) (by simpa using hs.pos)
    rw [show F.pushOff j 0 = F.curve j from funext fun t => by simp [pushOff]] at d2
    rw [add_zero] at d1 d2
    refine lt_of_lt_of_eq ?_ (congrArg₂ Link.planeCross (F.toLink.deriv_shadow_eq_of_sameParam hc)
      (F.toLink.deriv_shadow_eq_of_sameParam hlow))
    rw [Link.deriv_shadow, Link.deriv_shadow, d1.deriv, d2.deriv]
    norm_num [Link.planeCross]
  have hlab : ∀ b, (W.strand (c₀, b)).1 =
      f (topOf w c₀ (if b = (w.get c₀).2 then right (w.get c₀).1 else left (w.get c₀).1)) := by
    intro b
    refine ((component_inSlot c₀ b).symm.trans (hf.component_eq_slotTop W.toVisits.isProjectionVia
      (c₀, w.closureDiagram.inSlot c₀ b))).trans ((congrArg f (slotTop_inSlot c₀ b)).trans ?_)
    erw [slotPos_inSlot_eq_ite]
  have ht := hlab true
  have hfl := hlab false
  rw [hpos] at ht hfl
  exact ⟨hlow, hpos, ht.symm.trans hc.1, hfl.symm.trans hlow.1⟩

/-- For small offsets the block cable of a closed word, two strands for the component `j`, the
second of them for the copy, draws the link with a copy of `j`, the blackboard framing numbers are
those of the components, and the first crossing in the grid of the crossing of the site is that of
the upper branch over the copy. -/
theorem eventually_exists_cableCrossing (hs : F.CrossingSite i j p r)
    (W : w.closureDiagram.Drawing F.toLink) (hf : w.LabelsPositions F.toLink W.strand f)
    (hj : F.framing j = blackboardField (F.curve j)) {c₀ : Fin w.length}
    (hc : SameParam (W.strand (c₀, true)) (i, hs.upper)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ h : F.toLink.IsExtraCurve (F.pushOff j ε),
      ∃ hgen : (F.toLink.snoc h).IsGeneric,
        (∀ k, ((F.toLink.snoc h).blackboard hgen.immersed).framingNumber k =
          (F.toLink.blackboard W.generic.immersed).framingNumber
            (Fin.snoc (α := fun _ => Fin F.numComponents) id j k)) ∧
      ∃ (strand : Fin (w.blockCable fun q => if f q = j then 2 else 1).closureDiagram.numCrossings ×
          Bool → Fin (F.numComponents + 1) × ℝ)
        (g : Fin (∑ q, if f q = j then 2 else 1) → Fin (F.numComponents + 1))
        (c : Fin (w.blockCable fun q => if f q = j then 2 else 1).length),
        (w.blockCable fun q => if f q = j then 2 else 1).closureDiagram.IsProjectionVia
          (F.toLink.snoc h) strand ∧
        (w.blockCable fun q => if f q = j then 2 else 1).LabelsPositions (F.toLink.snoc h)
          strand g ∧
        (∀ P, f (finSigmaFinEquiv.symm P).1 ≠ j →
          g P = (f (finSigmaFinEquiv.symm P).1).castSucc) ∧
        (∀ P, f (finSigmaFinEquiv.symm P).1 = j → g P =
          if ((finSigmaFinEquiv.symm P).2 : ℕ) = 1 then Fin.last _ else j.castSucc) ∧
        (c : ℕ) = (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length ∧
        ((w.blockCable fun q => if f q = j then 2 else 1).get c).2 = true ∧
        SameParam (strand (c, true)) (i.castSucc, hs.upper - ε) ∧
        SameParam (strand (c, false)) (Fin.last _, hs.lower) := by
  classical
  obtain ⟨hlow, hpos, hfi, hfj⟩ := hs.crossing_labels W hf hc
  set s : Fin n → ℕ := fun q => if f q = j then 2 else 1 with hsdef
  let jc : w.closureDiagram.Component → ℕ := fun C => if W.componentEquiv C = j then 2 else 1
  have hsj : ∀ q, s q = jc (W.componentEquiv.symm (f q)) := fun q => by simp [jc, s]
  let o : Fin F.numComponents → ℝ := fun k => if k = j then 1 else 0
  obtain ⟨η, hη, hgap⟩ := exists_gap (fun x : Fin w.closureDiagram.numCrossings × Bool =>
    (W.strand x).2) hs.upper
  filter_upwards [W.eventually_exists_visits_placed jc o (half_pos hη),
    Ioo_mem_nhdsGT (show 0 < min (η / 2) r from lt_min (half_pos hη) hs.pos),
    self_mem_nhdsWithin] with ε hvis hεI (hε : 0 < ε) h
  obtain ⟨hεη, hεr⟩ := lt_min_iff.1 hεI.2
  set M := F.toLink.snoc h with hMdef
  -- the parallels are the components and the copy
  have hjc : ∀ k, jc (W.componentEquiv.symm k) = if k = j then 2 else 1 := fun k => by simp [jc]
  let eM : W.Parallels jc ≃ Fin M.numComponents := Equiv.ofBijective
    (fun P => if P.1 = j ∧ (P.2 : ℕ) = 0 then Fin.last _ else P.1.castSucc) <| by
    refine ⟨fun P Q e => ?_, fun k => ?_⟩
    · have hP := P.2.isLt.trans_le (hjc P.1).le
      have hQ := Q.2.isLt.trans_le (hjc Q.1).le
      by_cases h1 : P.1 = j ∧ (P.2 : ℕ) = 0 <;> by_cases h2 : Q.1 = j ∧ (Q.2 : ℕ) = 0 <;>
        simp only [h1, h2] at e
      · exact Drawing.parallels_ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
      · exact absurd e.symm (Fin.castSucc_lt_last _).ne
      · exact absurd e (Fin.castSucc_lt_last _).ne
      · obtain hk := Fin.castSucc_injective _ e
        refine Drawing.parallels_ext hk ?_
        by_cases hkj : P.1 = j
        · rw [if_pos hkj] at hP
          rw [if_pos (hk ▸ hkj)] at hQ
          have := fun e0 => h1 ⟨hkj, e0⟩
          have := fun e0 => h2 ⟨hk ▸ hkj, e0⟩
          omega
        · rw [if_neg hkj] at hP
          rw [if_neg (hk ▸ hkj)] at hQ
          omega
    · cases k using Fin.lastCases with
      | last => exact ⟨⟨j, ⟨0, by simp [hjc]⟩⟩, if_pos ⟨rfl, rfl⟩⟩
      | cast k =>
        by_cases hkj : k = j
        · exact ⟨⟨k, ⟨1, by simp [hjc, hkj]⟩⟩, if_neg fun e => Nat.one_ne_zero e.2⟩
        · exact ⟨⟨k, ⟨0, by simp [hjc, hkj]⟩⟩, if_neg fun e => hkj e.1⟩
  have heM : ∀ P, eM P = if P.1 = j ∧ (P.2 : ℕ) = 0 then Fin.last _ else P.1.castSucc :=
    fun P => rfl
  have hcurve : ∀ P, M.curve (eM P) = fun t =>
      F.curve P.1 t + W.shift ε P o • blackboardField (F.curve P.1) t := by
    intro P
    have hP := P.2.isLt.trans_le (hjc P.1).le
    funext t
    rw [heM, Drawing.shift]
    by_cases h1 : P.1 = j ∧ (P.2 : ℕ) = 0
    · simp [M, Link.snoc, h1, o, pushOff, hj]
    · rw [if_neg h1]
      by_cases hkj : P.1 = j
      · rw [if_pos hkj] at hP
        have : (P.2 : ℕ) = 1 := by
          have := fun e0 => h1 ⟨hkj, e0⟩
          omega
        simp [M, Link.snoc, this, o, hkj]
      · rw [if_neg hkj] at hP
        simp [M, Link.snoc, show (P.2 : ℕ) = 0 by omega, o, hkj]
  obtain ⟨V, hV, hnear⟩ := hvis M eM hcurve
  obtain ⟨strand, hproj, hlab, hgrid⟩ := exists_isProjectionVia_blockCable W hf hsj eM V hV
  refine ⟨V.generic, fun k => ?_, strand, fun P => eM ⟨f (finSigmaFinEquiv.symm P).1,
    Fin.cast (hsj _) (finSigmaFinEquiv.symm P).2.rev⟩, ?_⟩
  · obtain ⟨P, rfl⟩ := eM.surjective k
    refine (W.framingNumber_blackboard_parallel eM V hV P).trans (congrArg _ ?_)
    erw [heM]
    split
    · next e => exact e.1.trans (Fin.snoc_last (α := fun _ => Fin F.numComponents) _ _).symm
    · exact (Fin.snoc_castSucc (α := fun _ => Fin F.numComponents) j id P.1).symm
  -- the crossing of the upper branch over the copy
  have hcur : ∀ k, M.curve k.castSucc = F.curve k := fun k => by simp [M, Link.snoc]
  have hlast : M.curve (Fin.last _) = F.pushOff j ε := by simp [M, Link.snoc]
  obtain ⟨hu, -⟩ := hs.upper_eq (-ε) (by rw [abs_neg, abs_of_pos hε]; exact hεr.le)
  obtain ⟨hl, hlv⟩ := hs.lower_eq 0 (by simpa using hs.pos.le)
  rw [add_zero] at hl hlv
  rw [← sub_eq_add_neg] at hu
  have hz1 : M.curve i.castSucc (hs.upper - ε) 2 = 1 := by simp [hcur, hu]
  have hz2 : M.curve (Fin.last _) hs.lower 2 = -1 := by simp [hlast, pushOff, hl, hlv]
  have hmeet : M.shadow i.castSucc (hs.upper - ε) = M.shadow (Fin.last _) hs.lower := by
    simp [Link.shadow, hcur, hlast, pushOff, hu, hl, hlv]
  set a : Fin M.numComponents × ℝ := (i.castSucc, hs.upper - ε) with ha
  set b : Fin M.numComponents × ℝ := (Fin.last _, hs.lower) with hb
  have hab : ¬ SameParam b a := fun e => (Fin.castSucc_lt_last i).ne e.1.symm
  obtain ⟨hinj, hrange, hcross, -⟩ := id hproj
  obtain ⟨y, hy⟩ : ∃ y, strand y = (a.1, Int.fract a.2) := (hrange _).2
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, M.isDoublePoint_of_eq (q := b)
      (hmeet.symm.trans (M.shadow_eq_of_sameParam (M.sameParam_fract' a)))
      fun e => hab (SameParam.trans e (M.sameParam_fract' a))⟩
  have hya : SameParam (strand y) a := by rw [hy]; exact M.sameParam_fract' a
  obtain ⟨cy, by'⟩ := y
  have hother : SameParam (strand (cy, !by')) b := by
    have hm : M.shadow (strand (cy, !by')).1 (strand (cy, !by')).2 = M.shadow a.1 a.2 := by
      rw [M.shadow_eq_of_sameParam hya]
      cases by'
      exacts [(hcross cy).1, (hcross cy).1.symm]
    rcases V.generic.sameParam_or (p := b) (q := strand (cy, !by')) (r := a)
      (hmeet.symm.trans hm.symm) hmeet.symm with e | e | e
    · exact SameParam.symm e
    · exact absurd e hab
    · have := M.eq_of_sameParam_of_mem ((hrange _).1 ⟨_, rfl⟩).1 ((hrange _).1 ⟨_, rfl⟩).1
        (e.trans hya.symm)
      simpa using hinj this
  obtain rfl : by' = true := by
    by_contra hne
    rw [Bool.not_eq_true] at hne
    subst hne
    have h1 := (hcross cy).2.1
    rw [Bool.not_false] at hother
    rw [← M.curve_eq_of_sameParam hya, ← M.curve_eq_of_sameParam hother, hz1, hz2] at h1
    linarith
  obtain ⟨g, hgb, hg1, -, hg2⟩ := hgrid cy
  have hg := hgb true
  have hgc : g.1 = c₀ := by
    obtain ⟨m, hm⟩ := hnear (w.closureDiagram.cableNumbering jc g, true)
    have hvy := hV (w.closureDiagram.cableNumbering jc g, true)
    rw [← hg, hya.1] at hvy
    rw [← hg] at hm
    have hfst : (w.closureDiagram.cableVisitAt jc
        (w.closureDiagram.cableNumbering jc g, true)).1 = (g.1, true) := by
      rw [cableVisitAt_fst]; simp
    have hcomp : (W.strand (g.1, true)).1 = i := by
      rw [heM] at hvy
      split at hvy
      · exact absurd hvy (Fin.castSucc_lt_last i).ne
      · rw [← hfst]
        exact (Fin.castSucc_injective _ hvy).symm
    rw [hfst] at hm
    obtain ⟨k, hk⟩ := hya.2
    by_contra hne
    have hsep := hgap (g.1, true) fun m' hm' => hne (congrArg Prod.fst (W.injective
      (F.toLink.eq_of_sameParam_of_mem ((W.mem_range _).1 ⟨_, rfl⟩).1 ((W.mem_range _).1 ⟨_, rfl⟩).1
        (SameParam.trans (show SameParam (W.strand (g.1, true)) (i, hs.upper) from
          ⟨hcomp, m', hm'.symm⟩) hc.symm))))
    have := hsep (k - m)
    push_cast at this
    simp only [ha] at hk
    obtain ⟨m1, m2⟩ := abs_lt.1 hm
    rcases le_abs.1 this with h1 | h1 <;> linarith
  rw [hgc] at hg1
  have hg0 : (g.2.1 : ℕ) = 0 := by
    have hv : eM _ = (V.strand (w.closureDiagram.cableNumbering jc g, false)).1 := (hV _).symm
    rw [← hgb false] at hv
    rw [heM] at hv
    have hlast' : (strand (cy, false)).1 = Fin.last _ := hother.1
    rw [hlast'] at hv
    split at hv
    · next e =>
      have := e.2
      simp only [Drawing.parallelOf, cableVisitAt, Fin.val_cast] at this
      rw [Equiv.symm_apply_apply] at this
      exact this
    · exact absurd hv (Fin.castSucc_lt_last _).ne
  have hposc : ((w.blockCable s).get cy).2 = true := by
    refine (hcross cy).2.2.2 ?_
    rw [Bool.not_true] at hother
    rw [← M.deriv_shadow_eq_of_sameParam hya, ← M.deriv_shadow_eq_of_sameParam hother]
    have d1 : HasDerivAt (M.curve i.castSucc) !₂[1, 1, 0] (hs.upper - ε) := by
      rw [hcur, sub_eq_add_neg]
      exact hs.hasDerivAt_upper (by rwa [abs_neg, abs_of_pos hε])
    have d2 : HasDerivAt (M.curve (Fin.last _)) !₂[-1, 1, 0] hs.lower := by
      rw [hlast]
      simpa using hs.hasDerivAt_pushOff_lower ε (s := 0) (by simpa using hs.pos)
    show 0 < Link.planeCross (deriv (M.shadow i.castSucc) _) (deriv (M.shadow (Fin.last _)) _)
    erw [Link.deriv_shadow, Link.deriv_shadow]
    rw [d1.deriv, d2.deriv]
    norm_num [Link.planeCross]
  refine ⟨cy, hproj, hlab, fun P hP => ?_, fun P hP => ?_, le_antisymm ?_ hg1, hposc, hya, hother⟩
  · show eM _ = _
    erw [heM, if_neg fun e => hP e.1]
  · show eM _ = _
    erw [heM]
    have h2 : ∀ x : Fin (s (finSigmaFinEquiv.symm P).1), (x.rev : ℕ) = 0 ↔ (x : ℕ) = 1 :=
      fun x => by
      have hx : (x : ℕ) < 2 := x.isLt.trans_le (le_of_eq (by simp [s, hP]))
      have hs2 : s (finSigmaFinEquiv.symm P).1 = 2 := by simp [s, hP]
      rw [Fin.val_rev]
      omega
    simp only [Fin.val_cast, hP, true_and, h2]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · have := hg2 (by rw [hgc]; exact hpos) hg0
    rw [hgc, show s (topOf w c₀ (right (w.get c₀).1)) = 1 from if_neg (hfi.symm ▸ hs.ne)] at this
    exact Nat.lt_succ_iff.1 this

end SpatialFramedLink.CrossingSite

end Canon

end
