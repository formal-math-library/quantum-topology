import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Planar
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Regions

/-!
# Existence of pieces

A strand that sets off from a boundary point of a region into it leaves it at a boundary point,
arriving there. So a link in general position has a piece in every proper region whose ends are
numbered and in which no crossing is left outside the holes.

## Main results

* `Link.exists_isPiece`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon

lemma PictureRegion.eventually_notMem_other {d : ℕ} {R : PictureRegion d} (hR : R.IsProper)
    {i : Fin d} {P : ℝ × ℝ} (hP : P ∈ (R.hole i).carrier) :
    ∀ᶠ Q in 𝓝 P, Q ∈ openRoundDisc R.centre R.radius ∧ ∀ j ≠ i, Q ∉ (R.hole j).carrier := by
  have hopen : IsOpen (openRoundDisc R.centre R.radius) :=
    isOpen_lt (by fun_prop) continuous_const
  refine (show ∀ᶠ Q in 𝓝 P, Q ∈ openRoundDisc R.centre R.radius from
    hopen.mem_nhds (hR.subset i hP)).and ((eventually_all (ι := Fin d)).2 fun j => ?_)
  by_cases hj : j = i
  · exact Eventually.of_forall fun Q h => absurd hj h
  · filter_upwards [(R.hole j).isClosed_carrier.isOpen_compl.mem_nhds
      (Set.disjoint_left.1 (hR.disjoint (Ne.symm hj)) hP)] with Q hQ h
    exact hQ

namespace Link

variable {L : Link}

/-- The unit step forwards or backwards along a strand. -/
def dirSign (b : Bool) : ℝ := if b then 1 else -1

lemma dirSign_not (b : Bool) : dirSign (!b) = -dirSign b := by cases b <;> simp [dirSign]

lemma hasDerivAt_sqDist (L : Link) (c : ℝ × ℝ) (i : Fin L.numComponents) (s : ℝ) (b : Bool) :
    HasDerivAt (fun t => ((L.shadow i (s + dirSign b * t)).1 - c.1) ^ 2 +
      ((L.shadow i (s + dirSign b * t)).2 - c.2) ^ 2) (2 * dirSign b * L.radialSpeed c i s) 0 := by
  have hin : HasDerivAt (fun t => s + dirSign b * t) (dirSign b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (dirSign b)).const_add s
  have h₀ : HasDerivAt (L.shadow i) (deriv (L.shadow i) s) (s + dirSign b * 0) := by
    rw [mul_zero, add_zero]
    exact ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
  have h := h₀.scomp 0 hin
  have h₁ : HasDerivAt (fun t => (L.shadow i (s + dirSign b * t)).1)
      (dirSign b * (deriv (L.shadow i) s).1) 0 := by
    simpa [comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have h₂ : HasDerivAt (fun t => (L.shadow i (s + dirSign b * t)).2)
      (dirSign b * (deriv (L.shadow i) s).2) 0 := by
    simpa [comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have := ((h₁.sub_const c.1).pow 2).add ((h₂.sub_const c.2).pow 2)
  refine this.congr_deriv ?_
  simp [radialSpeed]
  ring

/-- A function with positive derivative is bigger just after. -/
lemma eventually_gt_of_deriv_pos {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h : 0 < g') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
  filter_upwards [(hg.tendsto_slope.eventually_const_lt h).filter_mono
    (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne'), self_mem_nhdsWithin] with t hs ht
  rw [slope_def_field, sub_zero, div_pos_iff] at hs
  rcases hs with hs | hs
  · linarith [hs.1]
  · exact absurd hs.2 (not_lt.2 (le_of_lt ht))

/-- A strand that touches a disc from outside at a point where it crosses the rim runs out. -/
lemma dirSign_mul_pos {c : ℝ × ℝ} {r : ℝ} {i : Fin L.numComponents} {s : ℝ} {b : Bool}
    (hon : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2)
    (hne : L.radialSpeed c i s ≠ 0)
    (hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), r ^ 2 < ((L.shadow i (s + dirSign b * t)).1 - c.1) ^ 2 +
      ((L.shadow i (s + dirSign b * t)).2 - c.2) ^ 2) :
    0 < dirSign b * L.radialSpeed c i s := by
  by_contra hneg
  have hlt : dirSign b * L.radialSpeed c i s < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (by cases b <;> simp [dirSign]) hne)
  have := eventually_gt_of_deriv_pos (L.hasDerivAt_sqDist c i s b).neg (by linarith)
  obtain ⟨t, ht, ht'⟩ := (hout.and this).exists
  simp only [mul_zero, add_zero, Pi.neg_apply, hon, neg_lt_neg_iff] at ht'
  linarith

lemma continuous_shadow_step (L : Link) (i : Fin L.numComponents) (s σ : ℝ) :
    Continuous fun t => L.shadow i (s + σ * t) :=
  (L.contDiff_shadow_infty i).continuous.comp (by fun_prop)

lemma tendsto_shadow_step (L : Link) (i : Fin L.numComponents) (s σ : ℝ) :
    Tendsto (fun t => L.shadow i (s + σ * t)) (𝓝[>] 0) (𝓝 (L.shadow i s)) := by
  have := (L.continuous_shadow_step i s σ).tendsto 0
  rw [mul_zero, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- A strand moves away from a point at which its shadow is immersed. -/
lemma eventually_shadow_ne {i : Fin L.numComponents} {s : ℝ} (b : Bool)
    (hd : deriv (L.shadow i) s ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), L.shadow i (s + dirSign b * t) ≠ L.shadow i s := by
  have hin : HasDerivAt (fun t => s + dirSign b * t) (dirSign b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (dirSign b)).const_add s
  have h₀ : HasDerivAt (L.shadow i) (deriv (L.shadow i) s) (s + dirSign b * 0) := by
    rw [mul_zero, add_zero]
    exact ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
  have h := h₀.scomp 0 hin
  have hne := h.eventually_ne (c := L.shadow i s)
    (smul_ne_zero (by cases b <;> simp [dirSign]) hd)
  exact hne.filter_mono (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  (hR : R.IsProper) (hh : ∀ i, L.IsHoleList (R.hole i) (hole i))
  (hrim : L.IsRimList R.centre R.radius rim)

include hR hh hrim

omit hR in
lemma setsOff_notMem_interior (x : ArcCode.Point k l) :
    ((setsOff hole rim x).1 0, (setsOff hole rim x).1 1) ∉ R.interior := by
  rintro ⟨hout, hholes⟩
  rcases x with ⟨i, j⟩ | o
  · exact hholes (mem_iUnion.2 ⟨i, (hh i).shadow_mem j⟩)
  · exact hrim.notMem_openRoundDisc o hout

/-- At each numbered end a strand sets off into the region in the direction of the flag. -/
theorem exists_germ (x : ArcCode.Point k l) :
    ∃ i s, L.curve i s = (setsOff hole rim x).1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      L.shadow i (s + dirSign (setsOff hole rim x).2 * t) ∈ R.interior := by
  have hsign : ∀ {c : ℝ × ℝ} {i s} {b : Bool}, L.radialSpeed c i s ≠ 0 →
      (b = true ↔ 0 < L.radialSpeed c i s) → 0 < dirSign b * L.radialSpeed c i s := by
    intro c i s b hne hb
    cases b
    · have : L.radialSpeed c i s < 0 := lt_of_le_of_ne (not_lt.1 fun h => by simpa using hb.2 h) hne
      simp only [dirSign, Bool.false_eq_true, if_false]
      linarith
    · simpa [dirSign] using hb.1 rfl
  have hshadow : ∀ {i s} {p : EuclideanSpace ℝ (Fin 3)}, L.curve i s = p →
      L.shadow i s = (p 0, p 1) := fun h => by rw [← h]; rfl
  rcases x with ⟨a, j⟩ | o
  · have hmem : ((hole a j).1 0, (hole a j).1 1) ∈ (R.hole a).carrier := (hh a).shadow_mem j
    have hnear : ∀ (i : Fin L.numComponents) (s σ : ℝ), L.curve i s = (hole a j).1 →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), L.shadow i (s + σ * t) ∈ openRoundDisc R.centre R.radius ∧
          ∀ b ≠ a, L.shadow i (s + σ * t) ∉ (R.hole b).carrier := fun i s σ hp =>
      (L.tendsto_shadow_step i s σ).eventually
        (PictureRegion.eventually_notMem_other hR (hshadow hp ▸ hmem))
    have hha := hh a
    cases hH : R.hole a with
    | disc c r =>
      rw [hH] at hha
      obtain ⟨i, s, hp, hne, hb⟩ := (show L.IsRimList c r (hole a) from hha).1 j
      refine ⟨i, s, hp, ?_⟩
      filter_upwards [hnear i s _ hp, eventually_gt_of_deriv_pos
        (L.hasDerivAt_sqDist c i s (hole a j).2) (by linarith [hsign hne hb])] with t ht hgt
      refine mem_interior_iff.2 ⟨ht.1, fun b => ?_⟩
      rcases eq_or_ne b a with rfl | hba
      · rw [hH]
        simp only [mul_zero, add_zero] at hgt
        rw [hshadow hp, IsRimList.sq_add_sq hha] at hgt
        exact not_le.2 hgt
      · exact ht.2 b hba
    | crossing P =>
      rw [hH] at hha hmem
      obtain ⟨hk, u, w, positive, hu, hw, -, hcross, -, -, he⟩ :=
        (show L.IsSlotList P (hole a) from hha)
      obtain ⟨p, hpc, hpd⟩ : ∃ p : Fin L.numComponents × ℝ,
          L.curve p.1 p.2 = (hole a j).1 ∧ deriv (L.shadow p.1) p.2 ≠ 0 := by
        rw [he j]
        generalize Fin.cast hk j = q
        fin_cases q <;> first
          | exact ⟨w, rfl, fun h => hcross (by simp [planeCross, h])⟩
          | exact ⟨u, rfl, fun h => hcross (by simp [planeCross, h])⟩
      refine ⟨p.1, p.2, hpc, ?_⟩
      filter_upwards [hnear p.1 p.2 _ hpc,
        eventually_shadow_ne (hole a j).2 hpd] with t ht hne
      refine mem_interior_iff.2 ⟨ht.1, fun b => ?_⟩
      rcases eq_or_ne b a with rfl | hba
      · rw [hH]
        intro hP
        exact hne ((show _ = P from hP).trans
          ((show _ = P from hmem).symm.trans (hshadow hpc).symm))
      · exact ht.2 b hba
  · obtain ⟨i, s, hp, hne, hb⟩ := hrim.1 o
    refine ⟨i, s, hp, ?_⟩
    have hon : ((L.shadow i s).1 - R.centre.1) ^ 2 + ((L.shadow i s).2 - R.centre.2) ^ 2 =
        R.radius ^ 2 := by rw [hshadow hp]; exact hrim.sq_add_sq o
    have hholes : ∀ᶠ Q in 𝓝 (L.shadow i s), ∀ a, Q ∉ (R.hole a).carrier :=
      eventually_all.2 fun a => (R.hole a).isClosed_carrier.isOpen_compl.mem_nhds
        fun h => (show _ < R.radius ^ 2 from hR.subset a h).ne hon
    show ∀ᶠ t in 𝓝[>] (0 : ℝ), L.shadow i (s + dirSign (!(rim o).2) * t) ∈ R.interior
    rw [dirSign_not]
    filter_upwards [(L.tendsto_shadow_step i s (-dirSign (rim o).2)).eventually hholes,
      eventually_gt_of_deriv_pos (L.hasDerivAt_sqDist R.centre i s (!(rim o).2)).neg
        (by rw [dirSign_not]; linarith [hsign hne hb])] with t ht hgt
    simp only [mul_zero, add_zero, Pi.neg_apply, hon, neg_lt_neg_iff, dirSign_not] at hgt
    exact mem_interior_iff.2 ⟨hgt, ht⟩

omit hR in
/-- A strand that leaves the region does so at a numbered end, where it arrives. -/
theorem exists_setsOff_eq {i : Fin L.numComponents} {s : ℝ} {b : Bool}
    (hout : L.shadow i s ∉ R.interior)
    (hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), L.shadow i (s + dirSign b * t) ∈ R.interior) :
    ∃ x, setsOff hole rim x = (L.curve i s, b) := by
  have hflag : ∀ {c : ℝ × ℝ} {x : PictureEnd}, x.1 = L.curve i s →
      (∃ i' s', L.curve i' s' = x.1 ∧ L.radialSpeed c i' s' ≠ 0 ∧
        (x.2 = true ↔ 0 < L.radialSpeed c i' s')) →
      L.radialSpeed c i s ≠ 0 ∧ (x.2 = true ↔ 0 < L.radialSpeed c i s) := by
    rintro c x hx ⟨i', s', hp, hne, hb⟩
    obtain ⟨rfl, n, rfl⟩ := L.eq_imp i i' s s' (hx.symm.trans hp.symm)
    simpa [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int] using And.intro hne hb
  by_cases hhole : ∃ a, L.shadow i s ∈ (R.hole a).carrier
  · obtain ⟨a, ha⟩ := hhole
    have hha := hh a
    cases hH : R.hole a with
    | disc c r =>
      rw [hH] at hha ha
      have houtside : ∀ᶠ t in 𝓝[>] (0 : ℝ), r ^ 2 <
          ((L.shadow i (s + dirSign b * t)).1 - c.1) ^ 2 +
            ((L.shadow i (s + dirSign b * t)).2 - c.2) ^ 2 := by
        filter_upwards [hin] with t ht
        have := (mem_interior_iff.1 ht).2 a
        rw [hH] at this
        exact not_le.1 this
      have hon : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 := by
        refine le_antisymm ha (ge_of_tendsto' (x := 𝓝[>] (0 : ℝ))
          (f := fun t => max (r ^ 2) (((L.shadow i (s + dirSign b * t)).1 - c.1) ^ 2 +
            ((L.shadow i (s + dirSign b * t)).2 - c.2) ^ 2)) ?_ fun t => le_max_left _ _)
        refine (Tendsto.congr' ?_ (((show Continuous fun P : ℝ × ℝ =>
          (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 by fun_prop).tendsto _).comp
          (L.tendsto_shadow_step i s (dirSign b))))
        filter_upwards [houtside] with t ht
        simp [max_eq_right ht.le]
      obtain ⟨j, hj⟩ := (show L.IsRimList c r (hole a) from hha).2.1 i s hon
      obtain ⟨hne, hb⟩ := hflag hj ((show L.IsRimList c r (hole a) from hha).1 j)
      refine ⟨.inl ⟨a, j⟩, Prod.ext hj ?_⟩
      have hpos := dirSign_mul_pos hon hne houtside
      show (hole a j).2 = b
      cases b <;> simp only [dirSign, Bool.false_eq_true, if_false, if_true] at hpos
      · exact Bool.eq_false_iff.2 fun h => absurd (hb.1 h) (by linarith)
      · exact hb.2 (by linarith)
    | crossing P =>
      rw [hH] at hha ha
      obtain ⟨hk, u, w, positive, -, -, -, -, -, hfib, he⟩ :=
        (show L.IsSlotList P (hole a) from hha)
      obtain ⟨q, hq⟩ : ∃ q : Fin 4, ![(L.curve w.1 w.2, false), (L.curve u.1 u.2, positive),
          (L.curve w.1 w.2, true), (L.curve u.1 u.2, !positive)] q = ((L.curve i s, b) : PictureEnd) := by
        rcases hfib i s ha with h | h <;> rw [h] <;> cases b <;> cases positive <;>
          first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
      refine ⟨.inl ⟨a, Fin.cast hk.symm q⟩, ?_⟩
      show hole a (Fin.cast hk.symm q) = _
      rw [he]
      simpa using hq
  · push Not at hhole
    have hno : L.shadow i s ∉ openRoundDisc R.centre R.radius := fun h =>
      hout (mem_interior_iff.2 ⟨h, hhole⟩)
    have hinside : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((L.shadow i (s + dirSign b * t)).1 - R.centre.1) ^ 2 +
        ((L.shadow i (s + dirSign b * t)).2 - R.centre.2) ^ 2 < R.radius ^ 2 :=
      hin.mono fun t ht => (mem_interior_iff.1 ht).1
    have hon : ((L.shadow i s).1 - R.centre.1) ^ 2 + ((L.shadow i s).2 - R.centre.2) ^ 2 =
        R.radius ^ 2 := by
      refine le_antisymm (le_of_tendsto (((show Continuous fun P : ℝ × ℝ =>
        (P.1 - R.centre.1) ^ 2 + (P.2 - R.centre.2) ^ 2 by fun_prop).tendsto _).comp
        (L.tendsto_shadow_step i s (dirSign b))) ?_) (not_lt.1 hno)
      filter_upwards [hinside] with t ht
      exact ht.le
    obtain ⟨o, ho⟩ := hrim.2.1 i s hon
    obtain ⟨hne, hb⟩ := hflag ho (hrim.1 o)
    refine ⟨.inr o, Prod.ext ho ?_⟩
    show (!(rim o).2) = b
    have hneg : dirSign b * L.radialSpeed R.centre i s < 0 := by
      by_contra hpos
      have hgt := eventually_gt_of_deriv_pos (L.hasDerivAt_sqDist R.centre i s b) (by
        rcases (not_lt.1 hpos).eq_or_lt with h | h
        · exact absurd h.symm (mul_ne_zero (by cases b <;> simp [dirSign]) hne)
        · linarith)
      obtain ⟨t, ht, ht'⟩ := (hinside.and hgt).exists
      simp only [mul_zero, add_zero, hon] at ht'
      linarith
    cases b <;> simp only [dirSign, Bool.false_eq_true, if_false, if_true] at hneg
    · simp [hb.2 (by linarith)]
    · rw [Bool.eq_false_iff.2 fun h => absurd (hb.1 h) (by linarith)]; rfl

/-- Each numbered end is joined by a strand through the region to one with the opposite flag. -/
theorem exists_partner (x : ArcCode.Point k l) :
    ∃ y, (setsOff hole rim y).2 = !(setsOff hole rim x).2 ∧
      ((setsOff hole rim x).2 = true →
        L.RunsThrough R.interior (setsOff hole rim x).1 (setsOff hole rim y).1) ∧
      ((setsOff hole rim x).2 = false →
        L.RunsThrough R.interior (setsOff hole rim y).1 (setsOff hole rim x).1) := by
  obtain ⟨i, s, hp, hgerm⟩ := exists_germ hR hh hrim x
  set b := (setsOff hole rim x).2
  set σ := dirSign b with hσ
  have hsx : L.shadow i s ∉ R.interior := by
    rw [show L.shadow i s = ((setsOff hole rim x).1 0, (setsOff hole rim x).1 1) by
      rw [← hp]; rfl]
    exact setsOff_notMem_interior hh hrim x
  have hper : Periodic (fun t => L.shadow i (s + σ * t)) 1 := fun t => by
    show L.shadow i (s + σ * (t + 1)) = L.shadow i (s + σ * t)
    rw [mul_add, mul_one, ← add_assoc, hσ]
    cases b
    · simp only [dirSign, Bool.false_eq_true, if_false]
      simpa using L.shadow_add_int i (s + -1 * t) (-1)
    · simpa [dirSign] using L.shadow_add_int i (s + 1 * t) 1
  obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hgerm
  obtain ⟨δ, hδ, -, hend, hthrough⟩ := exists_exit_of_periodic (L.continuous_shadow_step i s σ)
    hper R.isOpen_interior (s := 0) (ε := ε) (by simpa using hsx) hε
    (fun t ht => hε' ⟨ht.1, by linarith [ht.2]⟩)
  rw [zero_add] at hend hthrough
  obtain ⟨y, hy⟩ := exists_setsOff_eq hh hrim (i := i) (s := s + σ * δ) (b := !b) hend (by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [dirSign_not, ← hσ, show s + σ * δ + -σ * t = s + σ * (δ - t) by ring]
    exact hthrough _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  refine ⟨y, by rw [hy], fun hb => ⟨i, s, δ, hδ, hp, ?_, hsx, ?_, fun u hu => ?_⟩,
    fun hb => ⟨i, s - δ, δ, hδ, ?_, ?_, ?_, ?_, fun u hu => ?_⟩⟩
  all_goals simp only [hσ, hb, dirSign, Bool.false_eq_true, if_false, if_true] at hend hthrough hy
  · rw [hy, one_mul]
  · simpa using hend
  · simpa using hthrough (u - s) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [hy, neg_one_mul, ← sub_eq_add_neg]
  · rw [sub_add_cancel, hp]
  · simpa [← sub_eq_add_neg] using hend
  · rwa [sub_add_cancel]
  · simpa using hthrough (s - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- A link in general position has a piece in a proper region with numbered ends and no crossing
left outside the holes. -/
theorem exists_isPiece (hL : L.IsGeneric)
    (hsimple : ∀ i j s t, L.shadow i s ∈ R.interior → L.shadow i s = L.shadow j t →
      L.curve i s = L.curve j t) :
    ∃ (A : ArcCode k l) (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.IsPiece R hole rim circle A.arc := by
  classical
  choose arc hflag hfwd hbwd using exists_partner hR hh hrim
  have hinj := setsOff_injective hR hh hrim
  have hinv : Involutive arc := fun x => by
    cases hx : (setsOff hole rim x).2
    · have hy : (setsOff hole rim (arc x)).2 = true := by rw [hflag, hx]; rfl
      refine hinj (Prod.ext ((hfwd _ hy).unique (hbwd x hx)) ?_)
      rw [hflag, hflag, Bool.not_not]
    · have hy : (setsOff hole rim (arc x)).2 = false := by rw [hflag, hx]; rfl
      refine hinj (Prod.ext ((hbwd _ hy).unique_left (hfwd x hx)) ?_)
      rw [hflag, hflag, Bool.not_not]
  let C := {i : Fin L.numComponents // ∀ s, L.shadow i s ∈ R.interior}
  have hcircle : Injective fun a : Fin (Fintype.card C) =>
      range (L.curve ((Fintype.equivFin C).symm a).1) := fun a a' h => by
    dsimp only at h
    obtain ⟨t, ht⟩ := (h ▸ mem_range_self (0 : ℝ) :
      L.curve ((Fintype.equivFin C).symm a).1 0 ∈ range (L.curve ((Fintype.equivFin C).symm a').1))
    exact (Fintype.equivFin C).symm.injective (Subtype.ext (L.eq_imp _ _ _ _ ht).1.symm)
  have hP : L.IsPiece R hole rim
      (fun a => range (L.curve ((Fintype.equivFin C).symm a).1)) arc :=
    ⟨hR, hh, hrim, hsimple, hinv, hflag, hfwd, hcircle, Set.ext fun X =>
      ⟨fun ⟨a, ha⟩ => ⟨_, ha.symm, ((Fintype.equivFin C).symm a).2⟩,
        fun ⟨i, hi, hin⟩ => ⟨Fintype.equivFin C ⟨i, hin⟩, by simp [hi]⟩⟩⟩
  have hne : ∀ x, arc x ≠ x := fun x h => by simpa [h] using hflag x
  exact ⟨.mk (Fintype.card C) (Involutive.toPerm arc hinv) hinv hne (hP.isPlanarPairing hL), _, hP⟩

end Link

end Canon
