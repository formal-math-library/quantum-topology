/-
The jump of the linking integral of an arc with its push-off towards the viewer when the amount
of the push-off passes the depth of a crossing of the arc with itself.
-/
import Canon.Lemmas.Tangle.BoardDepth
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.StrandLinking

/-!
# The jump of the linking integral of an arc with its push-off

Let `c` be an arc in the slab `|y| < 1` that meets the lines parallel to the `y`-axis through its
two end points only at these end points, as the arcs of a tangle do.  The linking integral
`GaussLinking.pushLinking c (fun _ => (0, -1, 0)) h` of the arc with its push-off by `h > 0`
towards the viewer is constant in `h` as long as no point of the arc lies at the depth `h` in
front of another one.  When `h` passes the depth `d` of exactly one such pair of points, at
which the projections of the two branches of the arc are transversal, the linking integral
jumps by `4π` times the sign of the crossing (`GaussLinking.pushLinking_jump`).

Off the depths of the pairs the linking integral is the Gauss linking integral of two closed
curves, the closed-up push-off and the closed-up arc
(`GaussLinking.pushLinking_eq_gaussLinking_closeUp`), and the jump is that of the Gauss linking
integral of two closed curves that pass through each other (`GaussLinking.gaussLinking_jump`).

For an arc of a tangle this is the jump of `TangleB.depthLinking` across the depth of a crossing
of the arc with itself (`TangleB.depthLinking_inl_sub_eq`).
-/

open Set Filter Topology

namespace GaussLinking

open TangleB.Curve

variable {c : ℝ → ℝ × ℝ × ℝ}

/-- Let `c` be an arc in the slab `|y| < 1` that meets the lines parallel to the `y`-axis
through its end points only at these end points.  Where the closed-up push-off of the arc by
`h > 0` towards the viewer meets the closed-up curve of the arc, both closed curves run along
the arc itself and not along their closing parts: the point is a point of the arc that lies at
the depth `h` in front of another point of the arc. -/
theorem closeUp_pushOff_eq_closeUp_imp (hbox : ∀ t ∈ Icc (0:ℝ) 1, |(c t).2.1| < 1)
    (hend : ∀ t ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {h : ℝ} (hh : 0 < h) {u v : ℝ}
    (he : closeUp (-3) (fun t => c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) u = closeUp 3 c v) :
    closeOffset u = 0 ∧ closeOffset v = 0 ∧
      c (closeParam v) = c (closeParam u) + h • ((0, -1, 0) : ℝ × ℝ × ℝ) := by
  have e1 : (c (closeParam u)).1 = (c (closeParam v)).1 := by
    have := congrArg Prod.fst he
    simpa only [closeUp_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      using this
  have e2 : (c (closeParam u)).2.1 - h - 3 * closeOffset u =
      (c (closeParam v)).2.1 + 3 * closeOffset v := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    simp only [closeUp_snd_fst, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul] at this
    linarith
  have e3 : (c (closeParam u)).2.2 = (c (closeParam v)).2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
    simpa only [closeUp_snd_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      using this
  have hu := closeParam_mem_Icc u
  have hv := closeParam_mem_Icc v
  have ou := closeOffset_mem_Icc u
  have ov := closeOffset_mem_Icc v
  have yu := abs_lt.1 (hbox _ hu)
  have yv := abs_lt.1 (hbox _ hv)
  -- neither curve is on a straight piece through an end point
  have hnu : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam u ≠ e := by
    intro e he' hpe
    have hve : closeParam v = e := hend _ hv e he' (by rw [← e1, hpe]) (by rw [← e3, hpe])
    rw [hpe, hve] at e2
    linarith [ou.1, ov.1]
  have hnv : ∀ e : ℝ, e = 0 ∨ e = 1 → closeParam v ≠ e := by
    intro e he' hpe
    exact hnu e he' (hend _ hu e he' (by rw [e1, hpe]) (by rw [e3, hpe]))
  have hOu : closeOffset u = 0 := by
    rcases closeOffset_or_closeParam u with h0 | h1 | h0' | h1'
    · exact h0
    · rw [h1] at e2
      linarith [ov.1, yu.2, yv.1]
    · exact absurd h0' (hnu 0 (Or.inl rfl))
    · exact absurd h1' (hnu 1 (Or.inr rfl))
  have hOv : closeOffset v = 0 := by
    rcases closeOffset_or_closeParam v with h0 | h1 | h0' | h1'
    · exact h0
    · rw [h1] at e2
      linarith [ou.1, yu.2, yv.1]
    · exact absurd h0' (hnv 0 (Or.inl rfl))
    · exact absurd h1' (hnv 1 (Or.inr rfl))
  refine ⟨hOu, hOv, ?_⟩
  rw [hOu, hOv] at e2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    exact e1.symm
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
    exact e3.symm

/-- The closed-up push-off towards the viewer of an arc that meets the lines parallel to the
`y`-axis through its end points only at these end points stays off the two half-lines issued
from the end points away from the viewer. -/
theorem closeUp_pushOff_ne_ray
    (hend : ∀ t ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {h : ℝ} (hh : 0 < h) (u : ℝ) {e : ℝ} (he : e = 0 ∨ e = 1) {l : ℝ} (hl : 0 ≤ l) :
    closeUp (-3) (fun t => c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) u ≠ c e + (0, l, 0) := by
  intro heq
  have e1 : (c (closeParam u)).1 = (c e).1 := by
    have := congrArg Prod.fst heq
    simpa only [closeUp_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      using this
  have e2 : (c (closeParam u)).2.1 - h - 3 * closeOffset u = (c e).2.1 + l := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq
    simp only [closeUp_snd_fst, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul] at this
    linarith
  have e3 : (c (closeParam u)).2.2 = (c e).2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
    simpa only [closeUp_snd_snd, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      using this
  rw [hend _ (closeParam_mem_Icc u) e he e1 e3] at e2
  linarith [(closeOffset_mem_Icc u).1]

/-- **The linking integral of an arc with its push-off as a Gauss linking integral of closed
curves.** Let `c` be an arc in the slab `|y| < 1` that meets the lines parallel to the `y`-axis
through its end points only at these end points.  If no point of the arc lies at the depth
`h > 0` in front of another one, the linking integral of the arc with its push-off by `h`
towards the viewer is the Gauss linking integral of the closed-up push-off and the closed-up
arc. -/
theorem pushLinking_eq_gaussLinking_closeUp (hc : ContDiff ℝ 1 c)
    (hbox : ∀ t ∈ Icc (0:ℝ) 1, |(c t).2.1| < 1)
    (hend : ∀ t ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {h : ℝ} (hh : 0 < h)
    (hno : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      c s ≠ c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) :
    pushLinking c (fun _ => (0, -1, 0)) h =
      gaussLinking 1 (closeUp (-3) fun t => c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ))
        (closeUp 3 c) := by
  have hβ : ContDiff ℝ 1 (closeUp (-3) fun t => c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ)) :=
    contDiff_closeUp (-3) (hc.add contDiff_const)
  refine arcLinking_eq_gaussLinking_closeUp hβ hc (closeUp_periodic _ _) ?_ ?_ ?_ ?_
  · intro u v he
    obtain ⟨-, -, e⟩ := closeUp_pushOff_eq_closeUp_imp hbox hend hh he
    exact hno _ (closeParam_mem_Icc v) _ (closeParam_mem_Icc u) e
  · intro u e he l hl
    exact closeUp_pushOff_ne_ray hend hh u he hl
  · intro s
    have h1 := (abs_lt.1 (hbox _ (closeParam_mem_Icc s))).2
    have h2 := (closeOffset_mem_Icc s).1
    simp only [closeUp_snd_fst, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      smul_eq_mul]
    linarith
  · intro v hv
    exact (abs_lt.1 (hbox v hv)).1.le

/-- **The jump of the linking integral of an arc with its push-off.** Let `c` be a twice
continuously differentiable arc in the slab `|y| < 1` that meets the lines parallel to the
`y`-axis through its end points only at these end points.  Suppose that for the depths `h`
between `h₁` and `h₂`, where `0 < h₁ < d < h₂`, the only pair of points of the arc of which
the first lies at the depth `h` in front of the second is the pair of the points of parameters
`s₀` and `t₀`, at the depth `d`, and that the projections to the plane `y = 0` of the velocities
of the arc at `s₀` and at `t₀` are linearly independent.  Then the linking integral of the arc
with its push-off by `h₁` towards the viewer exceeds that with its push-off by `h₂` by `4π`
times the sign of the determinant of the two velocities, the one of the point in front first,
and the vector `(0, -1, 0)` that points to the viewer. -/
theorem pushLinking_jump (hc : ContDiff ℝ 2 c) (hbox : ∀ t ∈ Icc (0:ℝ) 1, |(c t).2.1| < 1)
    (hend : ∀ t ∈ Icc (0:ℝ) 1, ∀ e : ℝ, e = 0 ∨ e = 1 → (c t).1 = (c e).1 →
      (c t).2.2 = (c e).2.2 → t = e)
    {d h₁ h₂ s₀ t₀ : ℝ} (hh₁ : 0 < h₁) (h₁d : h₁ < d) (hd₂ : d < h₂)
    (hs₀ : s₀ ∈ Icc (0:ℝ) 1) (ht₀ : t₀ ∈ Icc (0:ℝ) 1)
    (hpair : c s₀ = c t₀ + d • ((0, -1, 0) : ℝ × ℝ × ℝ))
    (honly : ∀ h ∈ Icc h₁ h₂, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      c s = c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) → s = s₀ ∧ t = t₀)
    (hD : det3 (deriv c s₀) (deriv c t₀) (0, -1, 0) ≠ 0) :
    pushLinking c (fun _ => (0, -1, 0)) h₁ - pushLinking c (fun _ => (0, -1, 0)) h₂ =
      4 * Real.pi * Real.sign (det3 (deriv c s₀) (deriv c t₀) (0, -1, 0)) := by
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  have hdiff : Differentiable ℝ c := hc.differentiable (by norm_num)
  -- a pair of depth between `h₁` and `h₂` has the depth `d`
  have hdepth : ∀ h ∈ Icc h₁ h₂, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      c s = c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) → h = d := by
    intro h hh s hs t ht e
    obtain ⟨rfl, rfl⟩ := honly h hh s hs t ht e
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (e.symm.trans hpair)
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at this
    linarith
  -- the two parameters of the pair are not end points
  have e1 : (c s₀).1 = (c t₀).1 := by
    have := congrArg Prod.fst hpair
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero] using this
  have e3 : (c s₀).2.2 = (c t₀).2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hpair
    simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero] using this
  have hne_end : ∀ e : ℝ, e = 0 ∨ e = 1 → s₀ ≠ e ∧ t₀ ≠ e := by
    intro e he
    have key : s₀ = e → t₀ = e → False := by
      intro h1 h2
      rw [h1, h2] at hpair
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hpair
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at this
      linarith
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · exact key h1 (hend t₀ ht₀ e he (by rw [← e1, h1]) (by rw [← e3, h1]))
    · exact key (hend s₀ hs₀ e he (by rw [e1, h2]) (by rw [e3, h2])) h2
  have hs₀' : s₀ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀.1 (Ne.symm (hne_end 0 (Or.inl rfl)).1),
      lt_of_le_of_ne hs₀.2 (hne_end 1 (Or.inr rfl)).1⟩
  have ht₀' : t₀ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀.1 (Ne.symm (hne_end 0 (Or.inl rfl)).2),
      lt_of_le_of_ne ht₀.2 (hne_end 1 (Or.inr rfl)).2⟩
  -- the times at which the closed-up curves pass through the two points
  obtain ⟨τ, -, hPτ, ⟨dτ, hdτ, hdτ', -⟩, hOτ, -, huniq⟩ := exists_closeParam_eq ht₀'
  obtain ⟨ρ, -, hPρ, ⟨dρ, hdρ, hdρ', -⟩, hOρ, -, huniq'⟩ := exists_closeParam_eq hs₀'
  -- the family of the closed-up push-offs and the closed-up arc
  set c₁ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u =>
    closeUp (-3) fun t => c t + (d - u) • ((0, -1, 0) : ℝ × ℝ × ℝ) with hc₁
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ => closeUp 3 c with hc₂
  have hfam : ∀ (D : ℝ) (w : ℝ × ℝ × ℝ),
      ContDiff ℝ 2 fun p : ℝ × ℝ => closeUp D (fun t => c t + (d - p.1) • w) p.2 := by
    intro D w
    have hg : ContDiff ℝ 2 fun p : ℝ × ℝ => c p.2 + (d - p.1) • w :=
      (hc.comp contDiff_snd).add ((contDiff_const.sub contDiff_fst).smul contDiff_const)
    exact_mod_cast contDiff_closeUp_family (n := 2) D (g := fun u t => c t + (d - u) • w)
      (by exact_mod_cast hg)
  have k₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => c₁ p.1 p.2 := hfam (-3) (0, -1, 0)
  have k₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => c₂ p.1 p.2 := by
    have h : ContDiff ℝ 2 (closeUp 3 c) := by
      exact_mod_cast contDiff_closeUp (n := 2) 3 (by exact_mod_cast hc)
    exact h.comp contDiff_snd
  have h0 : c₁ 0 τ = c₂ 0 ρ := by
    simp only [hc₁, hc₂, closeUp, hPτ, hPρ, hOτ.self_of_nhds, hOρ.self_of_nhds, sub_zero,
      mul_zero, Prod.mk_zero_zero, add_zero]
    exact hpair.symm
  have honly' : ∀ u ∈ Icc (d - h₂) (d - h₁), ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ (∃ m : ℤ, s = τ + m * 1) ∧ (∃ n : ℤ, t = ρ + n * 1) := by
    intro u hu s t hst
    have hh : d - u ∈ Icc h₁ h₂ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨hOs, hOt, e⟩ :=
      closeUp_pushOff_eq_closeUp_imp hbox hend (hh₁.trans_le hh.1) hst
    obtain ⟨hPt, hPs⟩ := honly _ hh _ (closeParam_mem_Icc t) _ (closeParam_mem_Icc s) e
    have hu0 : d - u = d := hdepth _ hh _ (closeParam_mem_Icc t) _ (closeParam_mem_Icc s) e
    refine ⟨by linarith, ?_, ?_⟩
    · obtain ⟨m, ⟨hm, -⟩ | ⟨-, hm⟩⟩ := huniq s hPs
      · exact ⟨m, by rw [hm, mul_one]⟩
      · rw [hOs] at hm
        exact absurd hm (by norm_num)
    · obtain ⟨n, ⟨hn, -⟩ | ⟨-, hn⟩⟩ := huniq' t hPt
      · exact ⟨n, by rw [hn, mul_one]⟩
      · rw [hOt] at hn
        exact absurd hn (by norm_num)
  -- the velocities of the two closed curves and the velocity of separation
  have hv₁ : deriv (c₁ 0) τ = dτ • deriv c t₀ := by
    simp only [hc₁]
    rw [deriv_closeUp_of_eventually ((hdiff _).add_const _) hdτ' hOτ, hPτ, deriv_add_const]
  have hv₂ : deriv (c₂ 0) ρ = dρ • deriv c s₀ := by
    simp only [hc₂]
    rw [deriv_closeUp_of_eventually (hdiff _) hdρ' hOρ, hPρ]
  have hw : deriv (fun v => c₁ v τ) 0 - deriv (fun v => c₂ v ρ) 0 = (0, 1, 0) := by
    have h1 : HasDerivAt (fun v : ℝ => c₁ v τ) ((0, 1, 0) : ℝ × ℝ × ℝ) 0 := by
      have h := ((((hasDerivAt_id (0:ℝ)).const_sub d).smul_const
        ((0, -1, 0) : ℝ × ℝ × ℝ)).const_add (c (closeParam τ))).add_const
          ((0, -3 * closeOffset τ, 0) : ℝ × ℝ × ℝ)
      have e : (-1 : ℝ) • ((0, -1, 0) : ℝ × ℝ × ℝ) = (0, 1, 0) := by simp
      rw [e] at h
      exact h
    have h2 : deriv (fun v : ℝ => c₂ v ρ) 0 = 0 := deriv_const _ _
    rw [h1.deriv, h2, sub_zero]
  have hdet : det3 (deriv (c₁ 0) τ) (deriv (c₂ 0) ρ)
      (deriv (fun v => c₁ v τ) 0 - deriv (fun v => c₂ v ρ) 0) =
      dτ * dρ * det3 (deriv c s₀) (deriv c t₀) (0, -1, 0) := by
    rw [hv₁, hv₂, hw, det3_smul_smul]
    simp only [det3]
    ring
  have hpos : 0 < dτ * dρ := mul_pos hdτ hdρ
  have key := gaussLinking_jump (T := 1) (a := d - h₂) (b := d - h₁) (s₀ := τ) (t₀ := ρ)
    one_pos (by linarith) (by linarith) k₁ k₂ (fun u s => closeUp_periodic _ _ s)
    (fun u s => closeUp_periodic _ _ s) h0 honly'
    (by rw [hdet]; exact mul_ne_zero hpos.ne' hD)
  rw [hdet, sign_mul_of_pos hpos] at key
  -- off the depth `d` the linking integrals are Gauss linking integrals of the closed curves
  have hno : ∀ h ∈ Icc h₁ h₂, h ≠ d → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      c s ≠ c t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) :=
    fun h hh hne s hs t ht e => hne (hdepth h hh s hs t ht e)
  rw [pushLinking_eq_gaussLinking_closeUp hc1 hbox hend hh₁
      (hno h₁ ⟨le_rfl, by linarith⟩ h₁d.ne),
    pushLinking_eq_gaussLinking_closeUp hc1 hbox hend (by linarith)
      (hno h₂ ⟨by linarith, le_rfl⟩ hd₂.ne')]
  simpa only [hc₁, hc₂, sub_sub_cancel] using key

end GaussLinking

namespace TangleB

variable {a c : ℕ}

/-- **The jump of the depth linking integral of an arc of a tangle.** If for the depths `h`
between `h₁` and `h₂`, where `0 < h₁ < d < h₂`, the arc `i` of the tangle has exactly one pair
of points of which the first lies at the depth `h` in front of the second, the pair of the
points of parameters `s₀` (in front) and `t₀` (behind), at the depth `d`, and the two branches
of the arc are transversal in the projection there, then the linking integral of the arc with
its push-off by `h₁` towards the viewer exceeds that with its push-off by `h₂` by `4π` times the
sign of the determinant of the projected velocities, the one of the point in front first. -/
theorem depthLinking_inl_sub_eq (T : TangleB a c) (i : Fin a) {d h₁ h₂ s₀ t₀ : ℝ}
    (hh₁ : 0 < h₁) (h₁d : h₁ < d) (hd₂ : d < h₂) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hpair : T.arc i s₀ = T.arc i t₀ + d • ((0, -1, 0) : ℝ × ℝ × ℝ))
    (honly : ∀ h ∈ Icc h₁ h₂, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.arc i s = T.arc i t + h • ((0, -1, 0) : ℝ × ℝ × ℝ) → s = s₀ ∧ t = t₀)
    (hD : det2 (proj (deriv (T.arc i) s₀)) (proj (deriv (T.arc i) t₀)) ≠ 0) :
    T.depthLinking (Sum.inl i) h₁ - T.depthLinking (Sum.inl i) h₂ =
      4 * Real.pi * Real.sign (det2 (proj (deriv (T.arc i) s₀)) (proj (deriv (T.arc i) t₀))) := by
  have hdet : ∀ A B : ℝ × ℝ × ℝ,
      det2 (proj A) (proj B) = GaussLinking.det3 A B (0, -1, 0) := by
    intro A B
    simp only [GaussLinking.det3, det2, proj]
    ring
  have hc : ContDiff ℝ 2 (T.arc i) :=
    (T.arc_contDiff i).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hdet] at hD ⊢
  exact GaussLinking.pushLinking_jump hc (fun t ht => abs_lt.2 (T.arc_snd_fst_mem_Ioo i ht))
    (fun t ht e he h1 h3 => T.arc_eq_of_proj_eq_end i ht he h1 h3) hh₁ h₁d hd₂ hs₀ ht₀ hpair
    honly hD

end TangleB
