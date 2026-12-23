import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Displacement

/-!
# Displacements small with their first two derivatives

A shift is a displacement of space-time vanishing on both ends whose values and first two
derivatives are small. It moves the ends not at all, and the tangent planes of a moved cobordism
are the planes moved by its differential.

## Main definitions

* `IsSmallShift ε w`: the displacement `w` is a shift of size `ε`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

/-- A smooth displacement that fixes both ends and is, with two derivatives, at most `ε`. -/
structure IsSmallShift (ε : ℝ) (w : SpaceTime → SpaceTime) : Prop where
  /-- The displacement is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- The first end stays. -/
  apply_zero : ∀ x, w (x, 0) = 0
  /-- The last end stays. -/
  apply_one : ∀ x, w (x, 1) = 0
  /-- The displacement is small. -/
  norm_le : ∀ p, ‖w p‖ ≤ ε
  /-- Its derivative is small. -/
  norm_fderiv_le : ∀ p, ‖fderiv ℝ w p‖ ≤ ε
  /-- Its second derivative is small. -/
  norm_fderiv_fderiv_le : ∀ p, ‖fderiv ℝ (fderiv ℝ w) p‖ ≤ ε

/-- Moving nothing is a shift of every size. -/
theorem isSmallShift_zero {ε : ℝ} (hε : 0 ≤ ε) :
    IsSmallShift ε fun _ : SpaceTime => (0 : SpaceTime) := by
  refine ⟨contDiff_const, fun _ => rfl, fun _ => rfl, fun _ => ?_, fun _ => ?_, fun p => ?_⟩
  · simpa using hε
  · simpa using hε
  · rw [show fderiv ℝ (fun _ : SpaceTime => (0 : SpaceTime)) = fun _ => 0 from
      funext fun x => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply]
    refine le_trans (le_of_eq ?_) hε
    exact ContinuousLinearMap.opNorm_zero

namespace IsSmallShift

variable {ε ε' : ℝ} {w : SpaceTime → SpaceTime}

/-- A shift is one of every larger size. -/
theorem mono (h : IsSmallShift ε w) (hle : ε ≤ ε') : IsSmallShift ε' w :=
  ⟨h.contDiff, h.apply_zero, h.apply_one, fun p => (h.norm_le p).trans hle,
    fun p => (h.norm_fderiv_le p).trans hle, fun p => (h.norm_fderiv_fderiv_le p).trans hle⟩

/-- The size is not negative. -/
theorem nonneg (h : IsSmallShift ε w) : 0 ≤ ε := (norm_nonneg _).trans (h.norm_le 0)

/-- A shift is Lipschitz with its size. -/
theorem norm_sub_le (h : IsSmallShift ε w) (p q : SpaceTime) : ‖w p - w q‖ ≤ ε * ‖p - q‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.contDiff.differentiable (by simp) x) (fun x _ => h.norm_fderiv_le x)
    (mem_univ q) (mem_univ p)

/-- The differential of a moved point. -/
theorem hasFDerivAt (h : IsSmallShift ε w) (p : SpaceTime) :
    HasFDerivAt (fun q => q + w q) (ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p) p :=
  (hasFDerivAt_id p).add (h.contDiff.differentiable (by simp) p).hasFDerivAt

/-- On the ends a shift does not move. -/
theorem apply_eq_zero (h : IsSmallShift ε w) {p : SpaceTime} (hp : p.2 ∈ ({0, 1} : Set ℝ)) :
    w p = 0 := by
  rcases hp with hp | hp
  · rw [← Prod.mk.eta (p := p), hp, h.apply_zero]
  · rw [← Prod.mk.eta (p := p), mem_singleton_iff.1 hp, h.apply_one]

/-- On the ends horizontal vectors do not move. -/
theorem fderiv_apply_eq_zero (h : IsSmallShift ε w) {p : SpaceTime} (hp : p.2 ∈ ({0, 1} : Set ℝ))
    {v : SpaceTime} (hv : v.2 = 0) : fderiv ℝ w p v = 0 := by
  have h1 : HasDerivAt (fun r : ℝ => w (p + r • v)) (fderiv ℝ w p v) 0 := by
    refine (h.contDiff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h0 : (fun r : ℝ => w (p + r • v)) = fun _ => 0 := funext fun r =>
    h.apply_eq_zero (by simpa [hv] using hp)
  rw [h0] at h1
  exact (hasDerivAt_const (0 : ℝ) (0 : SpaceTime)).unique h1 |>.symm

/-- A shift of size at most one half is a diffeomorphism of space-time. -/
theorem exists_equiv (h : IsSmallShift ε w) (hε : ε ≤ 1 / 2) :
    ∃ e : SpaceTime ≃ SpaceTime, ⇑e = (fun q => q + w q) ∧ ContDiff ℝ ∞ e ∧
      ContDiff ℝ ∞ e.symm := by
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ := exists_displacement_isotopy h.contDiff fun x =>
    NNReal.coe_le_coe.1 ((h.norm_fderiv_le x).trans (hε.trans_eq (by simp)))
  exact ⟨⟨T 1, U 1, hUT 1, hTU 1⟩, funext hT1,
    hT.comp (contDiff_const.prodMk contDiff_id), hU.comp (contDiff_const.prodMk contDiff_id)⟩

/-- Moved points differ when the points do. -/
theorem injective (h : IsSmallShift ε w) (hε : ε ≤ 1 / 2) :
    Injective fun q => q + w q := by
  obtain ⟨e, he, -⟩ := h.exists_equiv hε
  exact he ▸ e.injective

/-- A moved point is on an end only if the point is. -/
theorem eq_of_add_mem (h : IsSmallShift ε w) (hε : ε ≤ 1 / 2) {p : SpaceTime}
    (hp : (p + w p).2 ∈ ({0, 1} : Set ℝ)) : p + w p = p := by
  have := h.apply_eq_zero hp
  rw [h.injective hε (show (p + w p) + w (p + w p) = p + w p by rw [this, add_zero])]

/-- A shift of size at most one half keeps inner times inner. -/
theorem snd_mem_Ioo_iff (h : IsSmallShift ε w) (hε : ε ≤ 1 / 2) (p : SpaceTime) :
    (p + w p).2 ∈ Ioo (0 : ℝ) 1 ↔ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ t : ℝ, t = 0 ∨ t = 1 → |(w p).2| ≤ |p.2 - t| / 2 := fun t ht => by
    have h0 : w (p.1, t) = 0 := by
      rcases ht with rfl | rfl
      exacts [h.apply_zero _, h.apply_one _]
    have := h.norm_sub_le p (p.1, t)
    rw [h0, sub_zero] at this
    have hn : ‖p - (p.1, t)‖ = |p.2 - t| := by simp [Prod.norm_def]
    rw [hn] at this
    exact (norm_snd_le (w p)).trans
      (this.trans ((mul_le_mul_of_nonneg_right hε (abs_nonneg _)).trans_eq (by ring)))
  have h0 := abs_le.1 (key 0 (.inl rfl))
  have h1 := abs_le.1 (key 1 (.inr rfl))
  simp only [sub_zero, Prod.snd_add, mem_Ioo] at h0 ⊢
  rcases abs_cases p.2 with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
    rcases abs_cases (p.2 - 1) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith

/-- The tangent vectors of a moved set are the moved tangent vectors. -/
theorem mem_tangentSpan_image_iff (h : IsSmallShift ε w) (hε : ε ≤ 1 / 2) {A : Set SpaceTime}
    {p v : SpaceTime} : v ∈ tangentSpan ((fun q => q + w q) '' A) (p + w p) ↔
      ∃ u ∈ tangentSpan A p, u + fderiv ℝ w p u = v := by
  obtain ⟨e, he, hs, hs'⟩ := h.exists_equiv hε
  have hep : e p = p + w p := congrFun he p
  rw [← he, ← hep, LinkCobordism.mem_tangentSpan_image_iff (hs.differentiable (by simp))
    (hs'.differentiable (by simp)), Equiv.symm_apply_apply]
  have hD : fderiv ℝ e p = ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p := by
    rw [he]; exact (h.hasFDerivAt p).fderiv
  constructor
  · intro hv
    refine ⟨_, hv, ?_⟩
    have := congrArg (fun L : SpaceTime →L[ℝ] SpaceTime => L (fderiv ℝ e.symm (e p) v)) hD
    simp only [add_apply, ContinuousLinearMap.id_apply] at this
    rw [← this]
    exact EndFixed.fderiv_apply_fderiv_symm (hs.differentiable (by simp))
      (hs'.differentiable (by simp)) p v
  · rintro ⟨u, hu, rfl⟩
    have h1 : u + fderiv ℝ w p u = fderiv ℝ e p u := by simp [hD]
    rw [h1]
    simpa [EndFixed.fderiv_symm_fderiv (hs.differentiable (by simp))
      (hs'.differentiable (by simp))] using hu

/-- A shift after a shift is a shift. -/
theorem comp {w' : SpaceTime → SpaceTime} (h : IsSmallShift ε w) (h' : IsSmallShift ε' w')
    (hε : ε ≤ 1 / 2) : IsSmallShift (ε + 3 * ε') fun p => w p + w' (p + w p) := by
  have h0 := h'.nonneg
  have hd : ∀ p, HasFDerivAt (fun p => w p + w' (p + w p))
      (fderiv ℝ w p + (fderiv ℝ w' (p + w p)).comp
        (ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p)) p := fun p =>
    (h.contDiff.differentiable (by simp) p).hasFDerivAt.add
      ((h'.contDiff.differentiable (by simp) _).hasFDerivAt.comp p (h.hasFDerivAt p))
  have hid : ∀ p, ‖ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p‖ ≤ 3 / 2 := fun p =>
    (norm_add_le _ _).trans (by
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := SpaceTime), h.norm_fderiv_le p])
  refine ⟨h.contDiff.add (h'.contDiff.comp (contDiff_id.add h.contDiff)),
    fun x => by simp [h.apply_zero, h'.apply_zero], fun x => by simp [h.apply_one, h'.apply_one],
    fun p => (norm_add_le _ _).trans (by linarith [h.norm_le p, h'.norm_le (p + w p)]),
    fun p => ?_, fun p => ?_⟩
  · rw [(hd p).fderiv]
    refine (norm_add_le _ _).trans ?_
    have := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ w' (p + w p)) _).trans
      (mul_le_mul (h'.norm_fderiv_le _) (hid p) (norm_nonneg _) h0)
    linarith [h.norm_fderiv_le p]
  · have h1 : ContDiff ℝ 1 (fderiv ℝ w) :=
      h.contDiff.fderiv_right (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiff ℝ 1 (fderiv ℝ w') :=
      h'.contDiff.fderiv_right (WithTop.coe_le_coe.2 le_top)
    have hA : HasFDerivAt (fun q => fderiv ℝ w' (q + w q))
        ((fderiv ℝ (fderiv ℝ w') (p + w p)).comp
          (ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ w p)) p :=
      (h2.differentiable one_ne_zero _).hasFDerivAt.comp p (h.hasFDerivAt p)
    have hB := (h1.differentiable one_ne_zero p).hasFDerivAt.const_add
      (ContinuousLinearMap.id ℝ SpaceTime)
    rw [funext fun q => (hd q).fderiv,
      ((h1.differentiable one_ne_zero p).hasFDerivAt.fun_add (hA.clm_comp hB)).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [h.nonneg]) fun u =>
      ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (by linarith [h.nonneg]) (norm_nonneg u)) fun v => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    have bid : ∀ z, ‖z + fderiv ℝ w p z‖ ≤ 3 / 2 * ‖z‖ := fun z =>
      (ContinuousLinearMap.le_of_opNorm_le _ (hid p) z).trans_eq' (by simp)
    have bw := (fderiv ℝ (fderiv ℝ w) p u).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ w) p).le_of_opNorm_le (h.norm_fderiv_fderiv_le p) u) v
    have b1 := ((fderiv ℝ w' (p + w p)).le_of_opNorm_le (h'.norm_fderiv_le _)
      (fderiv ℝ (fderiv ℝ w) p u v)).trans (mul_le_mul_of_nonneg_left bw h0)
    have b2 := ((fderiv ℝ (fderiv ℝ w') (p + w p) (u + fderiv ℝ w p u)).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ w') (p + w p)).le_of_opNorm_le (h'.norm_fderiv_fderiv_le _) _)
      (v + fderiv ℝ w p v)).trans (mul_le_mul (mul_le_mul_of_nonneg_left (bid u) h0) (bid v)
        (norm_nonneg _) (by positivity))
    have hε' := mul_le_mul_of_nonneg_left hε h0
    refine (norm_add_le _ _).trans (le_trans (add_le_add bw ((norm_add_le _ _).trans
      (add_le_add b1 b2))) ?_)
    nlinarith [mul_le_mul_of_nonneg_right hε' (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
      mul_nonneg h0 (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

end IsSmallShift

end Canon
