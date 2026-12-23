/-
Tangles with the same oriented image over a window of the plane read the same word there.
-/
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Analysis.ReparamGluing

/-!
# Transfer of the word of a window, with a shift in the plane

The word that a tangle diagram reads in a window of the plane depends only on the oriented
image of the tangle over the window: if the oriented image of `T` over the window, moved by a
vector `(dx, 0, dz)`, is the oriented image of `S` over the moved window, then `S` reads in the
moved window what `T` reads in the window. The two tangles may have different numbers of
components and different boxes, and may differ outside the windows; this is how the word of a
part of a tangle is read, for instance of a factor of a tensor product.
`TangleB.IsWordIn.of_orientedCarrier` is the case of two tangles that agree at all points of
the heights of the window, up to a vertical shift.

* `TangleB.IsStrandWord.of_orientedCarrier_window`,
  `TangleB.IsClearLevel.of_orientedCarrier_window`,
  `TangleB.IsLevelWord.of_orientedCarrier_window`: one level.
* `TangleB.IsCross.of_orientedCarrier_window`, `TangleB.IsTurn.of_orientedCarrier_window`,
  `TangleB.IsLayerAt.of_orientedCarrier_window`: the nodes. For a turning point the two
  parametrisations differ near the point by a change of parameter, which multiplies the second
  derivative of the height at the critical point by a positive number.
* `TangleB.IsWordIn.of_orientedCarrier_window`: the word of a window.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c a' c' : ℕ} {T : TangleB a c} {S : TangleB a' c'}

/-- If the oriented image of `S` contains, moved by the vector `d`, the point of `T` with the
velocity `j`, then `S` has a point over the moved point, and its velocity is a positive multiple
of that of `j`. -/
theorem exists_mem_jets_add_of_mem_orientedCarrier {d : ℝ × ℝ × ℝ}
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hc : (j.1 + d, j.2) ∈ S.orientedCarrier) :
    ∃ j' ∈ S.jets, j'.1 = j.1 + d ∧ ∃ k : ℝ, 0 < k ∧ j'.2 = k • j.2 := by
  obtain ⟨u, hu, k, hk, e⟩ := S.exists_mem_jets_of_mem_orientedCarrier hc
  exact ⟨(j.1 + d, u), hu, rfl, k, hk, e⟩

/-- A point of `S` with its velocity lies, moved back by the vector `d`, over a point of `T`
with a positive multiple of the velocity, if the oriented image of `T` contains the moved
back point with this velocity. -/
theorem exists_mem_jets_sub_of_mem_orientedCarrier {d : ℝ × ℝ × ℝ}
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hc : (j'.1 + -d, j'.2) ∈ T.orientedCarrier) :
    ∃ j ∈ T.jets, j'.1 = j.1 + d ∧ ∃ k : ℝ, 0 < k ∧ j.2 = k • j'.2 := by
  obtain ⟨j, hj, e, hk⟩ := exists_mem_jets_add_of_mem_orientedCarrier (S := T) hc
  exact ⟨j, hj, by rw [e, neg_add_cancel_right], hk⟩

/-- The sign word of a level in a window is read from the oriented image over the window: a
tangle whose oriented image there is that of `T`, moved by `(dx, 0, dz)`, has the same sign
word in the moved window. -/
theorem IsStrandWord.of_orientedCarrier_window {x₀ x₁ z dx dz : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l)
    (hc : ∀ p v, x₀ < p.1 → p.1 < x₁ → p.2.2 = z →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsStrandWord (x₀ + dx) (x₁ + dx) (z + dz) l := by
  obtain ⟨js, hmem, hpw, hne, rfl⟩ := h
  have K : ∀ j, ∃ j', j ∈ T.levelJets x₀ x₁ z →
      j' ∈ S.jets ∧ j'.1 = j.1 + (dx, 0, dz) ∧ ∃ k : ℝ, 0 < k ∧ j'.2 = k • j.2 := by
    intro j
    by_cases hj : j ∈ T.levelJets x₀ x₁ z
    · obtain ⟨j', h1⟩ := exists_mem_jets_add_of_mem_orientedCarrier (S := S)
        ((hc j.1 j.2 hj.2.2.1 hj.2.2.2 hj.2.1).1 (T.jets_subset_orientedCarrier hj.1))
      exact ⟨j', fun _ => h1⟩
    · exact ⟨j, fun h => absurd h hj⟩
  choose Φ hΦ using K
  have hΦ' : ∀ j ∈ js, Φ j ∈ S.jets ∧ (Φ j).1 = j.1 + (dx, 0, dz) ∧
      ∃ k : ℝ, 0 < k ∧ (Φ j).2 = k • j.2 := fun j hj => hΦ j ((hmem j).1 hj)
  have hx : ∀ j ∈ js, (Φ j).1.1 = j.1.1 + dx := fun j hj => by rw [(hΦ' j hj).2.1]; rfl
  have hvert : ∀ j ∈ js, ∃ k : ℝ, 0 < k ∧ (Φ j).2.2.2 = k * j.2.2.2 := by
    intro j hj
    obtain ⟨k, hk, e⟩ := (hΦ' j hj).2.2
    exact ⟨k, hk, by rw [e]; rfl⟩
  refine ⟨js.map Φ, fun j' => ⟨fun hj' => ?_, fun hj' => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨-, hz, h0, h1⟩ := (hmem j).1 hj
    refine ⟨(hΦ' j hj).1, ?_, ?_, ?_⟩
    · rw [(hΦ' j hj).2.1]
      show j.1.2.2 + dz = z + dz
      rw [hz]
    · rw [hx j hj]
      linarith
    · rw [hx j hj]
      linarith
  · obtain ⟨hjS, hz, h0, h1⟩ := hj'
    have hp1 : (j'.1 + -(dx, 0, dz)).1 = j'.1.1 - dx := by
      show j'.1.1 + -dx = _
      ring
    have hp2 : (j'.1 + -(dx, 0, dz)).2.2 = z := by
      show j'.1.2.2 + -dz = _
      linarith
    obtain ⟨j, hj, e, -⟩ := exists_mem_jets_sub_of_mem_orientedCarrier (T := T)
      (d := (dx, 0, dz)) (j' := j')
      ((hc _ j'.2 (by rw [hp1]; linarith) (by rw [hp1]; linarith) hp2).2
        (by rw [neg_add_cancel_right]; exact S.jets_subset_orientedCarrier hjS))
    have e' : j.1 = j'.1 + -(dx, 0, dz) := by rw [e, add_neg_cancel_right]
    have hjl : j ∈ js := (hmem j).2 ⟨hj, by rw [e']; exact hp2, by rw [e', hp1]; linarith,
      by rw [e', hp1]; linarith⟩
    have hΦj : Φ j = j' := by
      have h1 : (Φ j).1 = j'.1 := by rw [(hΦ' j hjl).2.1, e]
      exact Prod.ext h1 (snd_eq_of_mem_jets (hΦ' j hjl).1 hjS h1)
    exact hΦj ▸ List.mem_map_of_mem hjl
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {j j'} hj hj' hlt => ?_
    rw [hx j hj, hx j' hj']
    linarith
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨k, hk, e⟩ := hvert j hj
    rw [e]
    exact mul_ne_zero hk.ne' (hne j hj)
  · unfold jetSigns
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨k, hk, e⟩ := hvert j hj
    refine decide_eq_decide.2 ?_
    show j.2.2.2 < 0 ↔ (Φ j).2.2.2 < 0
    rw [e, ← not_le, ← not_le, mul_nonneg_iff_of_pos_left hk]

/-- A level with no point over the ends of a window: a tangle whose points over the two ends of
the moved window at the moved height are points of `T`, moved by `(dx, 0, dz)`, has no point
there either. -/
theorem IsClearLevel.of_orientedCarrier_window {x₀ x₁ z dx dz : ℝ} (h : T.IsClearLevel x₀ x₁ z)
    (hc : ∀ p v, p.1 = x₀ ∨ p.1 = x₁ → p.2.2 = z →
      (p + (dx, 0, dz), v) ∈ S.orientedCarrier → (p, v) ∈ T.orientedCarrier) :
    S.IsClearLevel (x₀ + dx) (x₁ + dx) (z + dz) := by
  intro j' hj' hz
  by_contra hcon
  have hor : j'.1.1 = x₀ + dx ∨ j'.1.1 = x₁ + dx := by
    by_contra hno
    exact hcon ⟨fun e => hno (Or.inl e), fun e => hno (Or.inr e)⟩
  have hp1 : (j'.1 + -(dx, 0, dz)).1 = j'.1.1 - dx := by
    show j'.1.1 + -dx = _
    ring
  have hp2 : (j'.1 + -(dx, 0, dz)).2.2 = z := by
    show j'.1.2.2 + -dz = _
    linarith
  have hor' : (j'.1 + -(dx, 0, dz)).1 = x₀ ∨ (j'.1 + -(dx, 0, dz)).1 = x₁ := by
    rw [hp1]
    rcases hor with e | e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨j, hj, e, -⟩ := exists_mem_jets_sub_of_mem_orientedCarrier (T := T)
    (d := (dx, 0, dz)) (j' := j') (hc _ j'.2 hor' hp2
      (by rw [neg_add_cancel_right]; exact S.jets_subset_orientedCarrier hj'))
  have e' : j.1 = j'.1 + -(dx, 0, dz) := by rw [e, add_neg_cancel_right]
  obtain ⟨n0, n1⟩ := h j hj (by rw [e']; exact hp2)
  rw [e'] at n0 n1
  exact hor'.elim n0 n1

/-- A regular level of a window is read from the oriented image over the closed window at this
height: a tangle whose oriented image there is that of `T`, moved by `(dx, 0, dz)`, reads the
same sign word in the moved window. -/
theorem IsLevelWord.of_orientedCarrier_window {x₀ x₁ z dx dz : ℝ} {l : List Bool}
    (h : T.IsLevelWord x₀ x₁ z l) (hx : x₀ ≤ x₁)
    (hc : ∀ p v, x₀ ≤ p.1 → p.1 ≤ x₁ → p.2.2 = z →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsLevelWord (x₀ + dx) (x₁ + dx) (z + dz) l := by
  refine ⟨h.1.of_orientedCarrier_window fun p v hp hz => (hc p v ?_ ?_ hz).2,
    h.2.of_orientedCarrier_window fun p v h0 h1 hz => hc p v h0.le h1.le hz⟩
  · rcases hp with e | e
    · exact e.ge
    · exact e ▸ hx
  · rcases hp with e | e
    · exact e ▸ hx
    · exact e.le

/-- A crossing is read from the oriented image over its point of the plane: a tangle whose
oriented image there is that of `T`, moved by `(dx, 0, dz)`, has a crossing of the same kind at
the moved point. -/
theorem IsCross.of_orientedCarrier_window {x z dx dz : ℝ} {p s t : Bool}
    (h : T.IsCross (x, z) p s t)
    (hc : ∀ r v, proj r = (x, z) →
      ((r, v) ∈ T.orientedCarrier ↔ (r + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsCross (x + dx, z + dz) p s t := by
  obtain ⟨j, hj, j', hj', hq, hq', hy, huniq, hv, hv', hslope, hp, hs, ht⟩ := h
  obtain ⟨J, hJ, eJ, k, hk, eJ2⟩ := exists_mem_jets_add_of_mem_orientedCarrier (S := S)
    ((hc j.1 j.2 hq).1 (T.jets_subset_orientedCarrier hj))
  obtain ⟨J', hJ', eJ', k', hk', eJ2'⟩ := exists_mem_jets_add_of_mem_orientedCarrier (S := S)
    ((hc j'.1 j'.2 hq').1 (T.jets_subset_orientedCarrier hj'))
  have hproj : ∀ r : ℝ × ℝ × ℝ, proj r = (x, z) → proj (r + (dx, 0, dz)) = (x + dx, z + dz) := by
    intro r hr
    have h1 : r.1 = x := congrArg Prod.fst hr
    have h2 : r.2.2 = z := congrArg Prod.snd hr
    show (r.1 + dx, r.2.2 + dz) = _
    rw [h1, h2]
  have hY : J.1.2.1 = j.1.2.1 := by
    rw [eJ]
    show j.1.2.1 + 0 = _
    rw [add_zero]
  have hY' : J'.1.2.1 = j'.1.2.1 := by
    rw [eJ']
    show j'.1.2.1 + 0 = _
    rw [add_zero]
  have hV : J.2.2.2 = k * j.2.2.2 := by rw [eJ2]; rfl
  have hV' : J'.2.2.2 = k' * j'.2.2.2 := by rw [eJ2']; rfl
  have hS : J.2.1 / J.2.2.2 = j.2.1 / j.2.2.2 := by
    rw [hV, eJ2]
    exact mul_div_mul_left _ _ hk.ne'
  have hS' : J'.2.1 / J'.2.2.2 = j'.2.1 / j'.2.2.2 := by
    rw [hV', eJ2']
    exact mul_div_mul_left _ _ hk'.ne'
  refine ⟨J, hJ, J', hJ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eJ]
    exact hproj _ hq
  · rw [eJ']
    exact hproj _ hq'
  · rw [hY, hY']
    exact hy
  · intro J'' hJ'' hq''
    have h1 : J''.1.1 = x + dx := congrArg Prod.fst hq''
    have h2 : J''.1.2.2 = z + dz := congrArg Prod.snd hq''
    have hpr : proj (J''.1 + -(dx, 0, dz)) = (x, z) := by
      show (J''.1.1 + -dx, J''.1.2.2 + -dz) = _
      rw [h1, h2, add_neg_cancel_right, add_neg_cancel_right]
    obtain ⟨j'', hj'', e, -⟩ := exists_mem_jets_sub_of_mem_orientedCarrier (T := T)
      (d := (dx, 0, dz)) (j' := J'') ((hc _ J''.2 hpr).2
        (by rw [neg_add_cancel_right]; exact S.jets_subset_orientedCarrier hJ''))
    have e' : j''.1 = J''.1 + -(dx, 0, dz) := by rw [e, add_neg_cancel_right]
    rcases huniq j'' hj'' (by rw [e']; exact hpr) with e₀ | e₀
    · exact Or.inl (by rw [e, e₀, eJ])
    · exact Or.inr (by rw [e, e₀, eJ'])
  · rw [hV]
    exact mul_ne_zero hk.ne' hv
  · rw [hV']
    exact mul_ne_zero hk'.ne' hv'
  · rw [hS, hS']
    exact hslope
  · rw [hY, hY']
    exact hp
  · rw [hs, hV, ← not_le, ← not_le, mul_nonneg_iff_of_pos_left hk]
  · rw [ht, hV', ← not_le, ← not_le, mul_nonneg_iff_of_pos_left hk']

/-! ### Turning points -/

/-- A turning point is read from the oriented image over a neighbourhood of its point of the
plane: a tangle whose oriented image over an open window round the point, moved by
`(dx, 0, dz)`, contains that of `T` has a turning point of the same kind at the moved point, if
it has no other point over the moved point. The window lies between the bottom and the top of
the box of `T`. -/
theorem IsTurn.of_orientedCarrier_window {x z x₀ x₁ z₀ z₁ dx dz : ℝ} {top s : Bool}
    (h : T.IsTurn (x, z) top s) (hx : x₀ < x ∧ x < x₁) (hz : z₀ < z ∧ z < z₁)
    (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ T.height)
    (hc : ∀ p v, x₀ < p.1 → p.1 < x₁ → z₀ < p.2.2 → p.2.2 < z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsTurn (x + dx, z + dz) top s := by
  obtain ⟨κ, t, ht, hq, hv, hsec, hne, hs, huniq⟩ := h
  have hpx : (T.comp κ t).1 = x := congrArg Prod.fst hq
  have hpz : (T.comp κ t).2.2 = z := congrArg Prod.snd hq
  -- the point of `S` over the moved point
  obtain ⟨j', hj', e1, k, hk, e2⟩ := exists_mem_jets_add_of_mem_orientedCarrier (S := S)
    (j := (T.comp κ t, deriv (T.comp κ) t)) (d := (dx, 0, dz))
    ((hc _ _ (by rw [hpx]; exact hx.1) (by rw [hpx]; exact hx.2) (by rw [hpz]; exact hz.1)
      (by rw [hpz]; exact hz.2)).1 (T.comp_mem_orientedCarrier κ ht))
  obtain ⟨κ', t', ht', rfl⟩ := S.mem_jets_iff_comp.1 hj'
  change S.comp κ' t' = T.comp κ t + (dx, 0, dz) at e1
  change deriv (S.comp κ') t' = k • deriv (T.comp κ) t at e2
  have hSx : (S.comp κ' t').1 = x + dx := by
    rw [e1]
    show (T.comp κ t).1 + dx = _
    rw [hpx]
  have hSz : (S.comp κ' t').2.2 = z + dz := by
    rw [e1]
    show (T.comp κ t).2.2 + dz = _
    rw [hpz]
  have hSv : (deriv (S.comp κ') t').2.2 = 0 := by
    rw [e2]
    show k * (deriv (T.comp κ) t).2.2 = 0
    rw [hv, mul_zero]
  have hdom' : t' ∈ familyDomain (a := a') (c := c') κ' := by
    rcases κ' with i | j
    · exact ht'
    · exact mem_univ t'
  -- the parameters near `t` are parameters of `T`
  have hdomT : ∀ᶠ τ in 𝓝 t, τ ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | j
    · have hend : ∀ p ∈ endLines T.width T.height, p.2.2 ≠ z := by
        rintro p ⟨-, -, -, e | e⟩ e'
        · linarith [hz.1]
        · linarith [hz.2]
      have hne0 : t ≠ 0 := fun e => hend _ (T.arc_zero_mem i) (by rw [← hpz, e]; rfl)
      have hne1 : t ≠ 1 := fun e => hend _ (T.arc_one_mem i) (by rw [← hpz, e]; rfl)
      exact Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm hne0)) (lt_of_le_of_ne ht.2 hne1)
    · exact Eventually.of_forall fun τ => mem_univ τ
  -- near `t` the component of `T`, moved, runs on the component of `S` near `t'`
  have hwin : ∀ᶠ τ in 𝓝 t, x₀ < (T.comp κ τ).1 ∧ (T.comp κ τ).1 < x₁ ∧
      z₀ < (T.comp κ τ).2.2 ∧ (T.comp κ τ).2.2 < z₁ := by
    have hc1 : ContinuousAt (fun τ => (T.comp κ τ).1) t :=
      (T.comp_contDiff κ).continuous.fst.continuousAt
    have hc2 : ContinuousAt (fun τ => (T.comp κ τ).2.2) t :=
      (T.comp_contDiff κ).continuous.snd.snd.continuousAt
    filter_upwards [hc1.eventually (lt_mem_nhds (hpx ▸ hx.1)),
      hc1.eventually (gt_mem_nhds (hpx ▸ hx.2)), hc2.eventually (lt_mem_nhds (hpz ▸ hz.1)),
      hc2.eventually (gt_mem_nhds (hpz ▸ hz.2))] with τ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hcar : ∀ᶠ τ in 𝓝 t, T.comp κ τ + (dx, 0, dz) ∈ S.carrier := by
    filter_upwards [hdomT, hwin] with τ hτ hw
    have h1 := (hc _ (deriv (T.comp κ) τ) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).1
      (T.comp_mem_orientedCarrier κ hτ)
    rw [← image_fst_orientedCarrier]
    exact ⟨_, h1, rfl⟩
  have htend : Tendsto (fun τ => T.comp κ τ + (dx, 0, dz)) (𝓝 t) (𝓝 (S.comp κ' t')) := by
    rw [e1]
    exact ((T.comp_contDiff κ).continuous.add continuous_const).tendsto t
  obtain ⟨ψ, hψs, hψt, hψd, hψe⟩ := MonotoneInterpolation.exists_local_reparam
    (γ := fun τ => T.comp κ τ + (dx, 0, dz)) (γ' := S.comp κ') (t₀ := t) (s₀ := t') (J := univ)
    (Eventually.of_forall fun τ => ((T.comp_contDiff κ).add contDiff_const).contDiffAt)
    (Eventually.of_forall fun σ => (S.comp_contDiff κ').contDiffAt) e1.symm
    (by
      rw [deriv_add_const]
      intro e
      exact hne (by rw [e]; rfl))
    (S.comp_deriv_ne_zero κ' ht') uniqueDiffWithinAt_univ
    (by
      intro U hU
      rw [nhdsWithin_univ]
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      filter_upwards [hcar, htend.eventually (S.comp_separated κ' hdom' hε)] with τ h1 h2
      obtain ⟨σ, hσ, e⟩ := h2 h1
      exact ⟨σ, hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hσ), e⟩)
  rw [nhdsWithin_univ] at hψe
  -- the second derivatives of the two heights differ by a positive factor
  have hsec' : iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
      iteratedDeriv 2 (fun σ => (S.comp κ' σ).2.2) t' * deriv ψ t ^ 2 := by
    have hev' : (fun τ => (T.comp κ τ).2.2 + dz) =ᶠ[𝓝 t]
        fun τ => (fun σ => (S.comp κ' σ).2.2) (ψ τ) :=
      hψe.mono fun τ e => (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e).symm
    have h2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hg2 : iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2 + dz) =
        iteratedDeriv 2 fun τ => (T.comp κ τ).2.2 := by
      rw [h2, h2, deriv_add_const']
    rw [← hg2, hev'.iteratedDeriv_eq 2, iteratedDeriv_two_comp (S.contDiff_comp_height κ')
      (hψs.self_of_nhds.of_le ENat.LEInfty.out), hψt, S.deriv_comp_height, hSv]
    ring
  have hsq : 0 < deriv ψ t ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hψd))
  rw [hsec'] at hsec
  refine ⟨κ', t', hdom', Prod.ext hSx hSz, hSv, ?_, ?_, ?_, ?_⟩
  · cases top
    · exact (mul_pos_iff_of_pos_right hsq).1 hsec
    · by_contra hcon
      exact absurd hsec (not_lt.2 (mul_nonneg (not_lt.1 hcon) hsq.le))
  · rw [e2]
    exact mul_ne_zero hk.ne' hne
  · rw [e2, hs]
    exact (mul_pos_iff_of_pos_left hk).symm
  · intro J hJ hqJ
    have h1 : J.1.1 = x + dx := congrArg Prod.fst hqJ
    have h2 : J.1.2.2 = z + dz := congrArg Prod.snd hqJ
    have hp1 : (J.1 + -(dx, 0, dz)).1 = x := by
      show J.1.1 + -dx = _
      rw [h1, add_neg_cancel_right]
    have hp2 : (J.1 + -(dx, 0, dz)).2.2 = z := by
      show J.1.2.2 + -dz = _
      rw [h2, add_neg_cancel_right]
    obtain ⟨j, hj, e, -⟩ := exists_mem_jets_sub_of_mem_orientedCarrier (T := T)
      (d := (dx, 0, dz)) (j' := J)
      ((hc _ J.2 (by rw [hp1]; exact hx.1) (by rw [hp1]; exact hx.2) (by rw [hp2]; exact hz.1)
        (by rw [hp2]; exact hz.2)).2
        (by rw [neg_add_cancel_right]; exact S.jets_subset_orientedCarrier hJ))
    have e' : j.1 = J.1 + -(dx, 0, dz) := by rw [e, add_neg_cancel_right]
    rw [e, huniq j hj (by rw [e']; exact Prod.ext hp1 hp2), e1]

/-! ### Layers and words -/

/-- A level with one node is read from the oriented image over a window round it: a tangle
whose oriented image over the window is that of `T`, moved by `(dx, 0, dz)`, reads the same
slab at the moved height in the moved window. The window lies between the bottom and the top of
the box of `T`. -/
theorem IsLayerAt.of_orientedCarrier_window {x₀ x₁ z z₀ z₁ dx dz : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z s) (hz : z₀ < z ∧ z < z₁) (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ T.height)
    (hc : ∀ p v, x₀ ≤ p.1 → p.1 ≤ x₁ → z₀ < p.2.2 → p.2.2 < z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsLayerAt (x₀ + dx) (x₁ + dx) (z + dz) s := by
  obtain ⟨hcl, x, h0, h1, hn, hL, hR⟩ := h
  have hlev : ∀ p v, x₀ ≤ p.1 → p.1 ≤ x₁ → p.2.2 = z →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier) :=
    fun p v hp0 hp1 hpz => hc p v hp0 hp1 (hpz ▸ hz.1) (hpz ▸ hz.2)
  refine ⟨hcl.of_orientedCarrier_window fun p v hp hpz => (hlev p v ?_ ?_ hpz).2, x + dx,
    by linarith, by linarith, ?_,
    hL.of_orientedCarrier_window fun p v hp0 hp1 hpz => hlev p v hp0.le (by linarith) hpz,
    hR.of_orientedCarrier_window fun p v hp0 hp1 hpz => hlev p v (by linarith) hp1.le hpz⟩
  · rcases hp with e | e
    · exact e.ge
    · rw [e]
      linarith
  · rcases hp with e | e
    · rw [e]
      linarith
    · exact e.le
  · have hnode : ∀ G : Gen RibbonCat.sig, T.IsNode (x, z) G → S.IsNode (x + dx, z + dz) G := by
      intro G hG
      cases G with
      | box b =>
        refine IsCross.of_orientedCarrier_window hG fun r v hr => ?_
        have e1 : r.1 = x := congrArg Prod.fst hr
        have e2 : r.2.2 = z := congrArg Prod.snd hr
        exact hlev r v (by rw [e1]; exact h0.le) (by rw [e1]; exact h1.le) e2
      | cup s' =>
        exact IsTurn.of_orientedCarrier_window hG ⟨h0, h1⟩ hz hz0 hz1
          fun p v hp0 hp1 => hc p v hp0.le hp1.le
      | cap s' =>
        exact IsTurn.of_orientedCarrier_window hG ⟨h0, h1⟩ hz hz0 hz1
          fun p v hp0 hp1 => hc p v hp0.le hp1.le
    exact hnode _ hn

/-- **Transfer of the word of a window.** Let the window `[x₀, x₁] × [z₀, z₁]` lie between the
bottom and the top of the box of `T`, and let `S` be a tangle whose oriented image over the
window moved by `(dx, dz)` is the oriented image of `T` over the window, moved by the vector
`(dx, 0, dz)`. Then `S` reads in the moved window the word that `T` reads in the window. -/
theorem IsWordIn.of_orientedCarrier_window {x₀ x₁ z₀ z₁ dx dz : ℝ} {w : List (Slab RibbonCat.sig)}
    (h : T.IsWordIn x₀ x₁ z₀ z₁ [] w) (hx : x₀ ≤ x₁) (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ T.height)
    (hc : ∀ p v, x₀ ≤ p.1 → p.1 ≤ x₁ → z₀ ≤ p.2.2 → p.2.2 ≤ z₁ →
      ((p, v) ∈ T.orientedCarrier ↔ (p + (dx, 0, dz), v) ∈ S.orientedCarrier)) :
    S.IsWordIn (x₀ + dx) (x₁ + dx) (z₀ + dz) (z₁ + dz) [] w := by
  obtain ⟨zs, ws, hpw, hmem, hitems, rfl, hreg⟩ := h
  have hitems' : List.Forall₂
      (fun z ws => S.IsItemAt (x₀ + dx) (x₁ + dx) [] (z + dz) ws) zs ws := by
    clear hreg hpw
    induction hitems with
    | nil => exact List.Forall₂.nil
    | @cons z ws zs wss hi _ ih =>
      refine List.Forall₂.cons ?_ (ih fun z' hz' => hmem z' (List.mem_cons_of_mem _ hz'))
      rcases hi with ⟨-, s, hs, rfl⟩ | ⟨m, hm, -⟩
      · have hlay : S.IsLayerAt (x₀ + dx) (x₁ + dx) (z + dz) s :=
          hs.of_orientedCarrier_window (hmem z List.mem_cons_self) hz0 hz1
            fun p v hp0 hp1 hq0 hq1 => hc p v hp0 hp1 hq0.le hq1.le
        exact Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, s, hlay, rfl⟩
      · exact absurd hm List.not_mem_nil
  refine ⟨zs.map (· + dz), ws, ?_, ?_, List.forall₂_map_left_iff.2 hitems', rfl, ?_⟩
  · exact List.pairwise_map.2 (hpw.imp fun hab => by linarith)
  · intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
    exact ⟨by linarith [(hmem z hz).1], by linarith [(hmem z hz).2]⟩
  · intro z' hz' hnot
    have hz : z' - dz ∈ Icc z₀ z₁ := ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    obtain ⟨⟨l, hl⟩, -⟩ := hreg (z' - dz) hz fun hzs =>
      hnot (List.mem_map.2 ⟨z' - dz, hzs, sub_add_cancel z' dz⟩)
    have hlev := hl.of_orientedCarrier_window (S := S) (dx := dx) (dz := dz) hx
      fun p v hp0 hp1 hpz => hc p v hp0 hp1 (hpz ▸ hz.1) (hpz ▸ hz.2)
    rw [sub_add_cancel] at hlev
    exact ⟨⟨l, hlev⟩, fun m hm => absurd hm List.not_mem_nil⟩

end TangleB
