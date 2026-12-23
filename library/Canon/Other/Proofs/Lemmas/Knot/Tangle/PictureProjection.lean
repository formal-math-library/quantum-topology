import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Picture

/-!
# A closed picture is a projection

A picture of a closed tangle code on a link whose shadow is immersed and has no other double
points than those of the picture is a projection: the link has a diagram with that unoriented
code. An edge of the picture is connected and passes no crossing, so it runs along the link from
one visit to the next in the direction in which it starts.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.Picture.exists_isProjectionOf`
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace Link

/-- Near a point of a link a smooth function gives the parameter of the points of the link. -/
lemma exists_parameter_near (L : Link) (i : Fin L.numComponents) (t₀ : ℝ) :
    ∃ U, IsOpen U ∧ L.curve i t₀ ∈ U ∧ ∃ σ : E → ℝ, ContDiffOn ℝ ∞ σ U ∧
      σ (L.curve i t₀) = t₀ ∧ ∀ y ∈ U, y ∈ L.image → L.curve i (σ y) = y := by
  obtain ⟨U, hU, τ, hτ, hτU⟩ := (L.componentKnot i).exists_local_parameter t₀
  rw [componentKnot_curve] at hU hτU
  set O := interior U ∩ (⋃ j : {j // j ≠ i}, range (L.curve j))ᶜ
  have hint : ∀ t, L.curve i t ∈ U → ∃ k : ℤ, τ (L.curve i t) = t + k := fun t ht => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp (hτU t ht))
    exact ⟨-k, by simp at hk; push_cast; linarith⟩
  obtain ⟨k, hk⟩ := hint t₀ (mem_of_mem_nhds hU)
  refine ⟨O, isOpen_interior.inter (isCompact_iUnion fun j : {j // j ≠ i} =>
      L.isCompact_range_curve j).isClosed.isOpen_compl, ⟨mem_interior_iff_mem_nhds.2 hU, ?_⟩,
    fun y => τ y - k, (hτ.mono (inter_subset_left.trans interior_subset)).sub contDiffOn_const,
    by linarith, fun y hy hyL => ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range]
    rintro ⟨j, hj⟩ t ht
    exact hj (L.eq_imp j i t t₀ ht).1
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyL
    obtain rfl : j = i := by
      by_contra hne
      exact hy.2 (mem_iUnion.2 ⟨⟨j, hne⟩, s, rfl⟩)
    obtain ⟨m, hm⟩ := hint s (interior_subset hy.1)
    simp only
    rw [hm, show s + (m : ℝ) - k = s + ((m - k : ℤ) : ℝ) by push_cast; ring, L.curve_add_int]

end Link

/-- A function with positive derivative to the right of a point is larger just after it. -/
lemma eventually_lt_of_hasDerivWithinAt {f : ℝ → ℝ} {v : ℝ} (h : HasDerivWithinAt f v (Ici 0) 0)
    (hv : 0 < v) : ∀ᶠ s in 𝓝[>] (0 : ℝ), f 0 < f s := by
  have hs := h.Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hs
  filter_upwards [hs.eventually (eventually_gt_nhds hv), self_mem_nhdsWithin] with s hs hpos
  rw [slope_def_field] at hs
  have := mul_pos hs (sub_pos.2 hpos)
  rw [div_mul_cancel₀ _ (sub_pos.2 hpos).ne'] at this
  linarith

namespace UnorientedVirtualTangleDiagram.Picture

variable {T : UnorientedVirtualTangleDiagram 0} {L : Link} {dbl : Set E}
  (P : T.Picture L.image dbl)

/-- Whether a slot is of the upper strand. -/
def slotUpper (s : Fin 4) : Bool := decide ((s : ℕ) % 2 = 1)

lemma pos_eq_slotUpper (c : Fin T.numCrossings) (s : Fin 4) :
    P.pos (.inl (c, if slotUpper s then 1 else 0)) = P.pos (.inl (c, s)) := by
  fin_cases s
  · rfl
  · rfl
  · exact (P.pos_add_two c 0).symm
  · exact (P.pos_add_two c 1).symm

lemma exists_parameter (x : Fin T.numCrossings × Bool) :
    ∃ p : Fin L.numComponents × ℝ,
      L.curve p.1 p.2 = P.pos (.inl (x.1, if x.2 then 1 else 0)) := by
  obtain ⟨i, t, h⟩ := mem_iUnion.1 (P.pos_mem_carrier (.inl (x.1, if x.2 then 1 else 0)))
  exact ⟨(i, t), h⟩

/-- A parameter of each branch at each crossing. -/
def param (x : Fin T.numCrossings × Bool) : Fin L.numComponents × ℝ :=
  (P.exists_parameter x).choose

lemma curve_param (x : Fin T.numCrossings × Bool) :
    L.curve (P.param x).1 (P.param x).2 = P.pos (.inl (x.1, if x.2 then 1 else 0)) :=
  (P.exists_parameter x).choose_spec

/-- The parameter of the branch of a slot. -/
def slotParam (a : Fin T.numCrossings × Fin 4) : Fin L.numComponents × ℝ :=
  P.param (a.1, slotUpper a.2)

lemma curve_slotParam (a : Fin T.numCrossings × Fin 4) :
    L.curve (P.slotParam a).1 (P.slotParam a).2 = P.pos (.inl a) := by
  rw [slotParam, curve_param, pos_eq_slotUpper]

/-- The direction of a slot is a multiple of the velocity of the link there, and the parameter
along the edge has that multiple as its rate. -/
lemma exists_rate (a : Fin T.numCrossings × Fin 4) :
    ∃ lam : ℝ, lam ≠ 0 ∧
      P.vel a = lam • deriv (L.curve (P.slotParam a).1) (P.slotParam a).2 ∧
      ∀ U : Set E, ∀ σ : E → ℝ, IsOpen U → P.pos (.inl a) ∈ U → ContDiffOn ℝ ∞ σ U →
        σ (P.pos (.inl a)) = (P.slotParam a).2 →
        (∀ y ∈ U, y ∈ L.image → L.curve (P.slotParam a).1 (σ y) = y) →
        ∃ r : ℝ, 0 < r ∧ HasDerivWithinAt (fun s => σ (P.arc (.inl a) s)) (r * lam) (Ici 0) 0 := by
  obtain ⟨r, hr, hd⟩ := P.germ a
  have hq := P.curve_slotParam a
  set i := (P.slotParam a).1
  set t := (P.slotParam a).2
  have hne : P.vel a ≠ 0 := fun h => by
    have := P.cross_pos a.1 a.2
    simp [h, Link.planeCross] at this
  have key : ∀ U : Set E, ∀ σ : E → ℝ, IsOpen U → P.pos (.inl a) ∈ U → ContDiffOn ℝ ∞ σ U →
      σ (P.pos (.inl a)) = t → (∀ y ∈ U, y ∈ L.image → L.curve i (σ y) = y) →
      P.vel a = fderiv ℝ σ (P.pos (.inl a)) (P.vel a) • deriv (L.curve i) t ∧
        HasDerivWithinAt (fun s => σ (P.arc (.inl a) s))
          (r * fderiv ℝ σ (P.pos (.inl a)) (P.vel a)) (Ici 0) 0 := by
    intro U σ hU hmem hσ hσt hinv
    have hσd : HasFDerivAt σ (fderiv ℝ σ (P.pos (.inl a))) (P.arc (.inl a) 0) := by
      rw [P.arc_zero]
      exact ((hσ.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hσd.comp_hasDerivWithinAt 0 hd
    rw [map_smul, smul_eq_mul] at h1
    refine ⟨?_, h1⟩
    have h2 := (((L.smooth i).differentiable (by simp)) t).hasDerivAt.scomp_hasDerivWithinAt_of_eq
      (x := (0 : ℝ)) h1 (by simp [P.arc_zero, hσt])
    have hev : P.arc (.inl a) =ᶠ[𝓝[Ici 0] 0] L.curve i ∘ (σ ∘ P.arc (.inl a)) := by
      filter_upwards [hd.continuousWithinAt.preimage_mem_nhdsWithin
        (hU.mem_nhds (by rwa [P.arc_zero])), mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with s hs hs1 hs0
      exact (hinv _ hs (P.arc_mem ⟨hs0, hs1.le⟩)).symm
    have h3 := h2.congr_of_eventuallyEq hev (by simp [P.arc_zero, hσt, hq])
    have h4 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd h3
    rw [mul_smul] at h4
    exact smul_right_injective _ hr.ne' h4
  obtain ⟨U, hU, hmem, σ, hσ, hσt, hinv⟩ := L.exists_parameter_near i t
  rw [hq] at hmem hσt
  obtain ⟨h1, -⟩ := key U σ hU hmem hσ hσt hinv
  refine ⟨_, fun h => hne (by rw [h1, h, zero_smul]), h1, fun U' σ' hU' hmem' hσ' hσt' hinv' => ?_⟩
  obtain ⟨h1', h2'⟩ := key U' σ' hU' hmem' hσ' hσt' hinv'
  refine ⟨r, hr, ?_⟩
  rw [smul_left_injective ℝ (L.deriv_ne_zero i t) (h1.symm.trans h1')]
  exact h2'

/-- The rate of a slot along the link. -/
def rate (a : Fin T.numCrossings × Fin 4) : ℝ := (P.exists_rate a).choose

lemma rate_ne_zero (a : Fin T.numCrossings × Fin 4) : P.rate a ≠ 0 :=
  (P.exists_rate a).choose_spec.1

lemma rate_planeCross (c : Fin T.numCrossings) (s : Fin 4) :
    0 < P.rate (c, s) * P.rate (c, s + 1) * Link.planeCross
      (deriv (L.shadow (P.slotParam (c, s)).1) (P.slotParam (c, s)).2)
      (deriv (L.shadow (P.slotParam (c, s + 1)).1) (P.slotParam (c, s + 1)).2) := by
  have h := P.cross_pos c s
  rw [(P.exists_rate (c, s)).choose_spec.2.1, (P.exists_rate (c, s + 1)).choose_spec.2.1] at h
  have hsh : ∀ i t, deriv (L.shadow i) t = (deriv (L.curve i) t 0, deriv (L.curve i) t 1) :=
    fun i t => by
      have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd)).deriv
  rw [hsh, hsh]
  simp [Link.planeCross, rate] at h ⊢
  linarith

lemma slotUpper_add_two (s : Fin 4) : slotUpper (s + 2) = slotUpper s := by revert s; decide

lemma slotParam_add_two (c : Fin T.numCrossings) (s : Fin 4) :
    P.slotParam (c, s + 2) = P.slotParam (c, s) := by
  simp [slotParam, slotUpper_add_two]

lemma eq_or_add_two_or_ne :
    ∀ s s' : Fin 4, s' = s ∨ s' = s + 2 ∨ slotUpper s' ≠ slotUpper s := by decide

/-- Opposite slots run opposite ways along the link. -/
lemma rate_add_two (c : Fin T.numCrossings) (s : Fin 4) :
    decide (0 < P.rate (c, s + 2)) = !decide (0 < P.rate (c, s)) := by
  have h₁ := P.rate_planeCross c s
  have h₂ := P.rate_planeCross c (s + 1)
  rw [show s + 1 + 1 = s + 2 from add_assoc s 1 1, P.slotParam_add_two] at h₂
  set X := Link.planeCross (deriv (L.shadow (P.slotParam (c, s)).1) (P.slotParam (c, s)).2)
    (deriv (L.shadow (P.slotParam (c, s + 1)).1) (P.slotParam (c, s + 1)).2) with hX
  have hX' : Link.planeCross
      (deriv (L.shadow (P.slotParam (c, s + 1)).1) (P.slotParam (c, s + 1)).2)
      (deriv (L.shadow (P.slotParam (c, s)).1) (P.slotParam (c, s)).2) = -X := by
    simp [hX, Link.planeCross]; ring
  rw [hX'] at h₂
  have h : P.rate (c, s) * P.rate (c, s + 2) < 0 := by
    have := mul_pos h₁ h₂
    by_contra hcon
    nlinarith [mul_self_nonneg (P.rate (c, s + 1) * X), not_lt.1 hcon,
      mul_nonneg (not_lt.1 hcon) (mul_self_nonneg (P.rate (c, s + 1) * X))]
  rcases lt_or_gt_of_ne (P.rate_ne_zero (c, s)) with hs | hs
  · simp [hs.not_gt, pos_of_mul_neg_right h hs.le]
  · simp [hs, (neg_of_mul_neg_right h hs.le).not_gt]

lemma isCrossingList_param
    (hdbl : ∀ q ∈ L.image, ∀ q' ∈ L.image, q' ≠ q → q' 0 = q 0 → q' 1 = q 1 → q ∈ dbl)
    (honly : ∀ q ∈ L.image, ∀ q' ∈ L.image, ∀ q'' ∈ L.image,
      q' 0 = q 0 → q' 1 = q 1 → q'' 0 = q 0 → q'' 1 = q 1 → q = q' ∨ q = q'' ∨ q' = q'') :
    L.IsCrossingList P.param where
  shadow_eq c := by
    simp only [Link.shadow, P.curve_param]
    simpa using P.shadow_eq c
  height_lt c := by simpa [P.curve_param] using P.height_lt c
  eq_of_sameParam x y h := by
    have e := L.curve_eq_of_sameParam h
    rw [P.curve_param, P.curve_param] at e
    obtain ⟨c, β⟩ := x
    obtain ⟨c', β'⟩ := y
    obtain rfl : c = c' := (P.pos_inj _ _ e).symm
    have := P.height_lt c
    cases β <;> cases β' <;> first | rfl | (simp at e; rw [e] at this; exact absurd this (lt_irrefl _))
  exists_of_meet p q hsh hz := by
    simp only [Link.shadow, Prod.mk.injEq] at hsh
    have hp : L.curve p.1 p.2 ∈ L.image := mem_iUnion.2 ⟨p.1, p.2, rfl⟩
    have hq : L.curve q.1 q.2 ∈ L.image := mem_iUnion.2 ⟨q.1, q.2, rfl⟩
    have hne : L.curve q.1 q.2 ≠ L.curve p.1 p.2 := fun e => by simp [e] at hz
    obtain ⟨⟨c, s⟩, ha⟩ := P.exists_pos_of_mem hp (hdbl _ hp _ hq hne hsh.1.symm hsh.2.symm)
    have hc := Prod.ext_iff.1 (P.shadow_eq c)
    simp only at hc
    have h0 := P.pos_mem_carrier (.inl (c, 0))
    have h1 := P.pos_mem_carrier (.inl (c, 1))
    have hlt := P.height_lt c
    rw [← P.pos_eq_slotUpper] at ha
    have hpar : ∀ β : Bool, ∀ r : Fin L.numComponents × ℝ,
        P.pos (.inl (c, if β then 1 else 0)) = L.curve r.1 r.2 → SameParam (P.param (c, β)) r :=
      fun β r h => L.eq_imp _ _ _ _ ((P.curve_param (c, β)).trans h)
    cases hs : slotUpper s <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at ha
    · exfalso
      rcases honly _ hp _ hq _ h1 hsh.1.symm hsh.2.symm (by rw [← ha, hc.1]) (by rw [← ha, hc.2])
        with e | e | e
      · exact hne e.symm
      · rw [← ha] at e
        exact hlt.ne (congrArg (fun v : E => v 2) e)
      · rw [e] at hz
        rw [← ha] at hz
        exact lt_asymm hlt hz
    · refine ⟨c, hpar true p (by simpa using ha), hpar false q ?_⟩
      rcases honly _ hp _ hq _ h0 hsh.1.symm hsh.2.symm (by rw [← ha, hc.1]) (by rw [← ha, hc.2])
        with e | e | e
      · exact absurd e.symm hne
      · rw [← ha] at e
        exact absurd (congrArg (fun v : E => v 2) e.symm) hlt.ne
      · simpa using e.symm

/-- An edge that starts forwards ends at the next double point, where it runs in. -/
lemma edge_eq_next (a : Fin T.numCrossings × Fin 4) (ha : 0 < P.rate a) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hend : L.curve (P.slotParam a).1 ((P.slotParam a).2 + δ) ∈ dbl)
    (hfree : ∀ u ∈ Ioo (P.slotParam a).2 ((P.slotParam a).2 + δ),
      L.curve (P.slotParam a).1 u ∉ dbl) :
    ∃ b, T.edge (.inl a) = .inl b ∧ P.rate b < 0 ∧
      P.pos (.inl b) = L.curve (P.slotParam a).1 ((P.slotParam a).2 + δ) := by
  obtain ⟨b, hb⟩ : ∃ b, T.edge (.inl a) = .inl b := by
    rcases T.edge (.inl a) with b | i
    exacts [⟨b, rfl⟩, i.elim0]
  refine ⟨b, hb, ?_⟩
  have hqa := P.curve_slotParam a
  have hqb := P.curve_slotParam b
  set i := (P.slotParam a).1
  set t := (P.slotParam a).2
  set α := P.arc (.inl a)
  have hJ : ∀ u ∈ Icc t (t + δ), L.curve i u ∈ dbl → u = t ∨ u = t + δ := fun u hu hd => by
    by_contra h
    simp only [not_or] at h
    exact hfree u ⟨lt_of_le_of_ne hu.1 (Ne.symm h.1), lt_of_le_of_ne hu.2 h.2⟩ hd
  -- an open set that meets the link in the open stretch
  choose U hU hmU σ hσ hσt hinv using L.exists_parameter_near i
  set W := ⋃ u : Ioo t (t + δ), U u ∩ σ u ⁻¹' Ioo t (t + δ)
  have hW : IsOpen W := isOpen_iUnion fun u =>
    (hσ u).continuousOn.isOpen_inter_preimage (hU u) isOpen_Ioo
  have hWimage : ∀ y ∈ W, y ∈ L.image → y ∈ L.curve i '' Ioo t (t + δ) := fun y hy hyL => by
    obtain ⟨u, hu, hu'⟩ := mem_iUnion.1 hy
    exact ⟨_, hu', hinv u y hu hyL⟩
  have hcl : IsClosed (L.curve i '' Icc t (t + δ)) :=
    (isCompact_Icc.image (L.smooth i).continuous).isClosed
  -- the start of the edge runs forwards
  have hta : L.curve i t ∈ U t := hmU t
  obtain ⟨r, hr, hd⟩ := (P.exists_rate a).choose_spec.2.2 (U t) (σ t) (hU t) (hqa ▸ hta) (hσ t)
    (hqa ▸ hσt t) (fun y hy hy' => hinv t y hy hy')
  have h0 : σ t (α 0) = t := by rw [show α 0 = _ from P.arc_zero _, ← hqa, hσt]
  have hstart : ∀ᶠ s in 𝓝[>] (0 : ℝ), α s ∈ L.curve i '' Ioo t (t + δ) := by
    have hcα : ContinuousWithinAt α (Ioi 0) 0 :=
      ((P.continuousOn_arc _).continuousWithinAt (by simp)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)
    filter_upwards [eventually_lt_of_hasDerivWithinAt hd (mul_pos hr ha),
      (hd.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto.eventually
        (eventually_lt_nhds (show σ t (α 0) < t + δ by rw [h0]; linarith)),
      hcα.preimage_mem_nhdsWithin ((hU t).mem_nhds
        (show α 0 ∈ U t by rw [show α 0 = _ from P.arc_zero _, ← hqa]; exact hta)),
      Ioo_mem_nhdsGT one_pos] with s h1 h2 h3 h4
    exact ⟨_, ⟨(h0.symm.trans_lt h1), h2⟩, hinv t _ h3 (P.arc_mem (Ioo_subset_Icc_self h4))⟩
  -- so all of its inside does
  have hall : ∀ s ∈ Ioo (0 : ℝ) 1, α s ∈ L.curve i '' Ioo t (t + δ) := by
    have hmemW : ∀ y ∈ L.curve i '' Ioo t (t + δ), y ∈ W := by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_iUnion.2 ⟨⟨u, hu⟩, hmU u, by simp only [mem_preimage, hσt]; exact hu⟩
    intro s hs
    by_contra hcon
    have hsub : α '' Ioo 0 1 ⊆ W ∪ (L.curve i '' Icc t (t + δ))ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases h : α u ∈ L.curve i '' Icc t (t + δ)
      · obtain ⟨w, hw, e⟩ := h
        refine .inl (hmemW _ ⟨w, ⟨lt_of_le_of_ne hw.1 ?_, lt_of_le_of_ne hw.2 ?_⟩, e⟩)
        · rintro rfl
          exact P.arc_notMem _ u hu (show α u ∈ dbl by rw [← e, hqa]; exact P.pos_mem a)
        · rintro rfl
          exact P.arc_notMem _ u hu (show α u ∈ dbl by rw [← e]; exact hend)
      · exact .inr h
    obtain ⟨s₀, h₀, hs₀⟩ := (hstart.and (Ioo_mem_nhdsGT one_pos)).exists
    have hsW : α s ∈ (L.curve i '' Icc t (t + δ))ᶜ := by
      rintro ⟨w, hw, e⟩
      rcases hJ' : (hsub ⟨s, hs, rfl⟩) with h | h
      · exact hcon (hWimage _ h (P.arc_mem (Ioo_subset_Icc_self hs)))
      · exact h ⟨w, hw, e⟩
    obtain ⟨y, ⟨u, hu, rfl⟩, hyW, hyv⟩ :=
      (isPreconnected_Ioo.image α ((P.continuousOn_arc _).mono Ioo_subset_Icc_self)) W _ hW
        hcl.isOpen_compl hsub ⟨_, ⟨s₀, hs₀, rfl⟩, hmemW _ h₀⟩ ⟨_, ⟨s, hs, rfl⟩, hsW⟩
    exact hyv (image_mono Ioo_subset_Icc_self
      (hWimage _ hyW (P.arc_mem (Ioo_subset_Icc_self hu))))
  -- the end is one of the two ends of the stretch
  obtain ⟨u₁, hu₁, he₁⟩ : α 1 ∈ L.curve i '' Icc t (t + δ) := by
    refine hcl.closure_subset_iff.2 (?_ : α '' Ioo 0 1 ⊆ _)
      (((P.continuousOn_arc _).continuousWithinAt (by simp)).mono Ioo_subset_Icc_self
        |>.mem_closure_image (by rw [closure_Ioo zero_ne_one]; simp))
    rintro _ ⟨s, hs, rfl⟩
    exact image_mono Ioo_subset_Icc_self (hall s hs)
  have hα1 : α 1 = P.pos (.inl b) := by rw [show α 1 = _ from P.arc_one _, hb]
  have hu₁' := hJ u₁ hu₁ (by rw [he₁, hα1]; exact P.pos_mem b)
  rw [hα1] at he₁
  -- the parameter at the far end
  obtain ⟨hib, k, hk⟩ := L.eq_imp _ _ _ _ (he₁.trans hqb.symm)
  set t' := (P.slotParam b).2
  have hcurve : ∀ y, L.curve (P.slotParam b).1 y = L.curve i y := fun y => by rw [← hib]
  obtain ⟨Ub, hUb, hmb, σb, hσb, hσbt, hinvb⟩ := L.exists_parameter_near (P.slotParam b).1 t'
  obtain ⟨r', hr', hd'⟩ :=
    (P.exists_rate b).choose_spec.2.2 Ub σb hUb (hqb ▸ hmb) hσb (hqb ▸ hσbt) hinvb
  have h0' : σb (P.arc (.inl b) 0) = t' := by rw [P.arc_zero, ← hqb, hσbt]
  have hback : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (w : ℝ) (m : ℤ), w ∈ Ioo t (t + δ) ∧
      σb (P.arc (.inl b) s) = w + m := by
    have hcb : ContinuousWithinAt (P.arc (.inl b)) (Ioi 0) 0 :=
      ((P.continuousOn_arc _).continuousWithinAt (by simp)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)
    filter_upwards [hcb.preimage_mem_nhdsWithin (hUb.mem_nhds
      (show P.arc (.inl b) 0 ∈ Ub by rw [P.arc_zero, ← hqb]; exact hmb)),
      Ioo_mem_nhdsGT one_pos] with s h1 h2
    have e : P.arc (.inl b) s = α (1 - s) := by
      rw [← hb]
      exact P.arc_edge _ s (Ioo_subset_Icc_self h2)
    obtain ⟨w, hw, hwe⟩ := hall (1 - s) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hi := hinvb _ h1 (P.arc_mem (Ioo_subset_Icc_self h2))
    obtain ⟨-, m, hm⟩ := L.eq_imp _ _ _ _ ((hwe.trans e.symm).trans hi.symm)
    exact ⟨w, m, hw, hm⟩
  have hlim : Tendsto (fun s => σb (P.arc (.inl b) s)) (𝓝[>] 0) (𝓝 t') := by
    simpa [h0'] using (hd'.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
  have hne' := P.rate_ne_zero b
  rcases lt_or_gt_of_ne hne' with hneg | hpos
  · refine ⟨hneg, ?_⟩
    rcases hu₁' with rfl | rfl
    · rcases hδ1.eq_or_lt with rfl | hlt
      · rw [← he₁, show t + 1 = t + ((1 : ℤ) : ℝ) by simp, L.curve_add_int]
      exfalso
      have hdn : HasDerivWithinAt (fun s => -σb (P.arc (.inl b) s)) (-(r' * P.rate b)) (Ici 0) 0 :=
        hd'.neg
      obtain ⟨s, ⟨w, m, hw, hm⟩, hlt', hgt⟩ := (hback.and
        ((eventually_lt_of_hasDerivWithinAt hdn (neg_pos.2 (mul_neg_of_pos_of_neg hr' hneg))).and
          (hlim.eventually (eventually_gt_nhds (show t' - (1 - δ) < t' by linarith))))).exists
      simp only [h0', neg_lt_neg_iff, hm] at hlt' hgt
      obtain ⟨hw1, hw2⟩ := hw
      have hn : ((m - k : ℤ) : ℝ) < 0 := by push_cast; linarith
      have hn' : ((-1 : ℤ) : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at hn'
      have : (m - k : ℤ) < 0 := by exact_mod_cast hn
      omega
    · exact he₁.symm
  · exfalso
    by_cases hend' : u₁ = t ∨ δ = 1
    · -- the edge would come back to its own slot
      have hpos' : P.pos (.inl b) = P.pos (.inl a) := by
        rw [← hqa, ← he₁]
        rcases hend' with rfl | rfl
        · rfl
        · rcases hu₁' with rfl | rfl
          · rfl
          · rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, L.curve_add_int]
      obtain ⟨c, s⟩ := a
      obtain ⟨c', s'⟩ := b
      obtain rfl : c' = c := P.pos_inj _ _ hpos'
      rcases eq_or_add_two_or_ne s s'
        with rfl | rfl | hs
      · exact T.edge_ne _ hb
      · have := P.rate_add_two c' s
        simp [hpos, ha] at this
      · rw [← P.pos_eq_slotUpper, ← P.pos_eq_slotUpper _ s] at hpos'
        have := P.height_lt c'
        cases h1 : slotUpper s' <;> cases h2 : slotUpper s <;> simp [h1, h2] at hs hpos' <;>
          simp [hpos'] at this
    · simp only [not_or] at hend'
      obtain rfl := hu₁'.resolve_left hend'.1
      have hlt : δ < 1 := lt_of_le_of_ne hδ1 hend'.2
      obtain ⟨s, ⟨w, m, hw, hm⟩, hgt, hlt'⟩ := (hback.and
        ((eventually_lt_of_hasDerivWithinAt hd' (mul_pos hr' hpos)).and
          (hlim.eventually (eventually_lt_nhds (show t' < t' + (1 - δ) by linarith))))).exists
      simp only [h0', hm] at hlt' hgt
      obtain ⟨hw1, hw2⟩ := hw
      have hn : ((0 : ℤ) : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
      have hn' : ((m - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at hn hn'
      omega

/-- Each component of the link passes a crossing of the picture. -/
lemma exists_param_fst (i : Fin L.numComponents) : ∃ x, (P.param x).1 = i := by
  obtain ⟨x, t, ht, hx⟩ := (P.cover _).1 (mem_iUnion.2 ⟨i, 0, rfl⟩ : L.curve i 0 ∈ L.image)
  rcases x with a | j
  swap
  · exact j.elim0
  obtain ⟨m, hm⟩ := L.exists_subset_range
    (isPreconnected_Icc.image _ (P.continuousOn_arc (.inl a)))
    ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact P.arc_mem hs)
  obtain ⟨u, hu⟩ := hm ⟨t, ht, hx⟩
  obtain ⟨w, hw⟩ := hm ⟨0, by simp, P.arc_zero _⟩
  refine ⟨(a.1, slotUpper a.2), ?_⟩
  have h1 := (L.eq_imp _ _ _ _ hu).1
  have h2 := (L.eq_imp _ _ _ _ ((P.curve_slotParam a).trans hw.symm)).1
  exact h2.trans h1

include P in
/-- A link with a closed picture of a code, an immersed shadow and no further double points has a
diagram of that code. -/
theorem exists_isProjectionOf (hT : T.numFreeCircles = 0)
    (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hdbl : ∀ q ∈ L.image, ∀ q' ∈ L.image, q' ≠ q → q' 0 = q 0 → q' 1 = q 1 → q ∈ dbl)
    (honly : ∀ q ∈ L.image, ∀ q' ∈ L.image, ∀ q'' ∈ L.image,
      q' 0 = q 0 → q' 1 = q 1 → q'' 0 = q 0 → q'' 1 = q 1 → q = q' ∨ q = q'' ∨ q' = q'') :
    ∃ D : LinkDiagram, D.IsProjectionOf L ∧
      D.toUnorientedDiagram.IsIso T.toUnorientedDiagram := by
  have hP := P.isCrossingList_param hdbl honly
  have hcross : ∀ c, 0 < P.rate (c, 0) * P.rate (c, 1) * Link.planeCross
      (deriv (L.shadow (P.param (c, false)).1) (P.param (c, false)).2)
      (deriv (L.shadow (P.param (c, true)).1) (P.param (c, true)).2) := fun c =>
    P.rate_planeCross c 0
  have hgen : L.IsGeneric := hP.isGeneric himm fun c h0 => by
    have := hcross c
    have e : Link.planeCross (deriv (L.shadow (P.param (c, false)).1) (P.param (c, false)).2)
        (deriv (L.shadow (P.param (c, true)).1) (P.param (c, true)).2) = 0 := by
      simp [Link.planeCross] at h0 ⊢
      linarith
    simp [e] at this
  obtain ⟨D, hD⟩ := LinkDiagram.exists_isProjectionOf hgen hP
  obtain ⟨e, hv, hfree, hs⟩ := hD.exists_equiv hP
  refine ⟨D, hD, ?_, e, fun c => decide (0 < P.rate (e c, 0)), ?_⟩
  · show D.numFreeCircles = T.numFreeCircles
    rw [hT, hfree, Nat.card_eq_zero]
    exact .inl ⟨fun ⟨i, hi⟩ => (P.exists_param_fst i).elim fun x hx => hi x hx⟩
  let φ : Fin D.numCrossings × Fin 4 → Fin T.numCrossings × Fin 4 :=
    fun x => (e x.1, x.2 + if decide (0 < P.rate (e x.1, 0)) then 2 else 0)
  show ∀ x, φ (D.edge x) = T.toUnorientedDiagram.edge (φ x)
  -- the slots that run out are those of the diagram
  have hout : ∀ x, decide (0 < P.rate (φ x)) = D.isOutgoing x := by
    rintro ⟨c, s⟩
    have h2 := P.rate_add_two (e c) 0
    have h3 := P.rate_add_two (e c) 1
    have hX : D.isPositive c = (decide (0 < P.rate (e c, 0)) ^^ decide (0 < P.rate (e c, 1))) := by
      have hc := hcross (e c)
      rw [Bool.eq_iff_iff, hs c]
      set X := Link.planeCross (deriv (L.shadow (P.param (e c, false)).1) (P.param (e c, false)).2)
        (deriv (L.shadow (P.param (e c, true)).1) (P.param (e c, true)).2) with hX
      rw [show Link.planeCross
        (deriv (L.shadow (P.param (e c, true)).1) (P.param (e c, true)).2)
        (deriv (L.shadow (P.param (e c, false)).1) (P.param (e c, false)).2) = -X by
          simp [hX, Link.planeCross]; ring, neg_pos]
      rcases lt_or_gt_of_ne (P.rate_ne_zero (e c, 0)) with a0 | a0 <;>
        rcases lt_or_gt_of_ne (P.rate_ne_zero (e c, 1)) with a1 | a1
      · simp [a0.not_gt, a1.not_gt]; nlinarith [mul_pos_of_neg_of_neg a0 a1]
      · simp [a0.not_gt, a1]; nlinarith [mul_neg_of_neg_of_pos a0 a1]
      · simp [a0, a1.not_gt]; nlinarith [mul_neg_of_pos_of_neg a0 a1]
      · simp [a0, a1]; nlinarith [mul_pos a0 a1]
    simp only [φ, LinkDiagram.isOutgoing, hX]
    have e2 : (0 : Fin 4) + 2 = 2 := rfl
    have e3 : (1 : Fin 4) + 2 = 3 := rfl
    rw [e2] at h2
    rw [e3] at h3
    have key : ∀ f : Fin 4 → Bool, f 2 = !f 0 → f 3 = !f 1 → ∀ s : Fin 4,
        f (s + if f 0 then 2 else 0) = ![false, f 0 ^^ f 1, true, !(f 0 ^^ f 1)] s := by decide
    exact key (fun s => decide (0 < P.rate (e c, s))) h2 h3 s
  have hedge : ∀ x, D.isOutgoing x = true → T.edge (.inl (φ x)) = .inl (φ (D.edge x)) := by
    intro x hx
    obtain ⟨c, s⟩ := x
    have hs' : s = D.outSlot c (slotUpper s) := by
      revert hx
      simp only [LinkDiagram.isOutgoing, LinkDiagram.outSlot]
      generalize D.isPositive c = p
      revert p s
      decide
    obtain ⟨y, hy, hyc, hmin⟩ := hv.2 (c, slotUpper s)
    simp only [← hs'] at hy
    set a := φ (c, s) with hadef
    have hpa : P.slotParam a = P.param (e c, slotUpper s) := by
      simp only [hadef, φ, slotParam]
      split_ifs <;> simp [slotUpper_add_two]
    have hra : 0 < P.rate a := of_decide_eq_true ((hout (c, s)).trans hx)
    simp only [Function.comp_apply, Prod.map, id_eq] at hyc hmin
    rw [← hpa] at hyc hmin
    set δ := circleGap (P.slotParam a).2 (P.param (e y.1, y.2)).2
    obtain ⟨k, hk⟩ := exists_add_circleGap (P.slotParam a).2 (P.param (e y.1, y.2)).2
    have hendpt : L.curve (P.slotParam a).1 ((P.slotParam a).2 + δ) =
        P.pos (.inl (e y.1, if y.2 then 1 else 0)) := by
      show L.curve _ ((P.slotParam a).2 + circleGap _ _) = _
      rw [hk, L.curve_add_int, ← hyc]
      exact P.curve_param (e y.1, y.2)
    obtain ⟨b, hb, hbneg, hbpos⟩ := P.edge_eq_next a hra (circleGap_pos _ _) (circleGap_le_one _ _)
      (hendpt ▸ P.pos_mem _) fun u hu hd => by
        obtain ⟨⟨c', s'⟩, hz⟩ :=
          P.exists_pos_of_mem (mem_iUnion.2 ⟨_, u, rfl⟩ : L.curve _ u ∈ L.image) hd
        rw [← P.curve_slotParam] at hz
        obtain ⟨hi, m, hm⟩ := L.eq_imp _ _ _ _ hz
        have := hmin (e.symm c', slotUpper s') (by simpa [slotParam] using hi)
        simp only [Equiv.apply_symm_apply] at this
        rw [show (P.param (c', slotUpper s')).2 = (P.slotParam (c', s')).2 from rfl] at this
        rw [circleGap_eq (b := (P.slotParam (c', s')).2) (d := u - (P.slotParam a).2)
          (by linarith [hu.1])
          (by linarith [hu.2, circleGap_le_one (P.slotParam a).2 (P.param (e y.1, y.2)).2])
          ⟨m, by linarith⟩] at this
        linarith [hu.2]
    rw [hb]
    -- both are the incoming slot at that branch
    set b' := φ (D.edge (c, s)) with hb'def
    have hin : decide (0 < P.rate b') = false := by
      rw [hout, D.isOutgoing_edge, hx]; rfl
    have hbup : P.pos (.inl b') = P.pos (.inl b) := by
      rw [hbpos, hendpt, hb'def, hy, ← P.pos_eq_slotUpper]
      have hup : slotUpper (φ (y.1, D.inSlot y.1 y.2)).2 = y.2 := by
        simp only [φ, LinkDiagram.inSlot]
        generalize decide (0 < P.rate (e y.1, 0)) = o
        generalize D.isPositive y.1 = p
        generalize y.2 = β
        revert o p β
        decide
      rw [hup]
    obtain ⟨c₁, s₁⟩ := b
    obtain ⟨c₂, s₂⟩ := b'
    obtain rfl : c₂ = c₁ := P.pos_inj _ _ hbup
    congr 2
    rcases eq_or_add_two_or_ne s₂ s₁ with rfl | rfl | hne
    · rfl
    · have := P.rate_add_two c₂ s₂
      rw [hin] at this
      simp [hbneg.not_gt] at this
    · rw [← P.pos_eq_slotUpper, ← P.pos_eq_slotUpper _ s₁] at hbup
      have := P.height_lt c₂
      cases h1 : slotUpper s₁ <;> cases h2 : slotUpper s₂ <;> simp [h1, h2] at hne hbup <;>
        simp [hbup] at this
  intro x
  show φ (D.edge x) = (Equiv.sumEmpty _ _) (T.edge (.inl (φ x)))
  cases hx : D.isOutgoing x
  · have h := hedge (D.edge x) (by rw [D.isOutgoing_edge, hx]; rfl)
    rw [D.edge_edge] at h
    rw [← h, T.edge_edge]
    rfl
  · rw [hedge x hx]
    rfl

end UnorientedVirtualTangleDiagram.Picture

end Canon

end
